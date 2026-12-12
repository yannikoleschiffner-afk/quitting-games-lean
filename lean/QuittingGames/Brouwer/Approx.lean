import Mathlib

/-!
# Brouwer degree, part 2: smooth approximation and compactness

* `exists_contDiff_approx`: a function continuous on a closed subset `K` of a finite-dimensional
  space is uniformly approximated on `K` by a `C^∞` function on the whole space (smooth partition of
  unity, `exists_contMDiffMap_forall_mem_convex_of_local_const`).
* `exists_pos_le_norm`: a continuous function without zeros on a compact set is bounded away from
  `0` there.
-/

open Set Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace QG.Brouwer

theorem exists_contDiff_approx {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set X} (hK : IsClosed K) {f : X → F} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → F, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, ‖g x - f x‖ < ε := by
  classical
  have : ProperSpace X := FiniteDimensional.proper ℝ X
  let t : X → Set F := fun x => if x ∈ K then ball (f x) ε else univ
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x
    by_cases hx : x ∈ K
    · simp only [t, hx, ite_true]; exact convex_ball _ _
    · simp only [t, hx, ite_false]; exact convex_univ
  have Hloc : ∀ x : X, ∃ c : F, ∀ᶠ y in 𝓝 x, c ∈ t y := by
    intro x
    by_cases hx : x ∈ K
    · refine ⟨f x, ?_⟩
      have h1 : ∀ᶠ y in 𝓝[K] x, dist (f y) (f x) < ε :=
        (hf x hx).tendsto (ball_mem_nhds _ hε)
      rw [eventually_nhdsWithin_iff] at h1
      filter_upwards [h1] with y hy
      by_cases hyK : y ∈ K
      · simp only [t, hyK, ite_true, mem_ball]; rw [dist_comm]; exact hy hyK
      · simp [t, hyK]
    · refine ⟨0, ?_⟩
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
      simp [t, show y ∉ K from hy]
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ, X)
    (n := (⊤ : ℕ∞)) ht Hloc
  refine ⟨g, contMDiff_iff_contDiff.mp g.contMDiff, fun x hx => ?_⟩
  have := hg x
  simp only [t, hx, ite_true, mem_ball, dist_eq_norm] at this
  exact this

theorem exists_pos_le_norm {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    {K : Set X} (hK : IsCompact K) {f : X → F} (hf : ContinuousOn f K)
    (h0 : ∀ x ∈ K, f x ≠ 0) : ∃ m > 0, ∀ x ∈ K, m ≤ ‖f x‖ := by
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · exact ⟨1, one_pos, by simp [hKe]⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne hf.norm
  exact ⟨‖f x₀‖, norm_pos_iff.mpr (h0 x₀ hx₀), fun x hx => hmin hx⟩

end QG.Brouwer
