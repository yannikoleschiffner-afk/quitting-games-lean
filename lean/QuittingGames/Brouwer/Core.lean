import Mathlib

/-!
# Brouwer degree, part 1: Heinz's integral and smooth homotopy invariance

Mathlib has no Brouwer degree, so we build the part the proof needs. Everything lives on
`Fin n → ℝ` (sup norm, Lebesgue measure), which is `QG.Vec n`.

* `bump n`: a smooth bump, `0` outside the ball of radius `1/2`, with integral `1`.
* `J F Ω = ∫_Ω φ(F x) · det DF(x) dx` (Heinz's formula with target value `0`).
* `J_homotopy`: `J` is the same at both ends of a smooth homotopy `H` with `‖H‖ ≥ 1` on
  `[0,1] × ∂Ω`.

Proof of `J_homotopy`. Let `ω = φ · vol` (an `n`-form on `ℝⁿ`) and `β = H^*ω`, cut off to `0` outside
`ℝ × Ω`. The cut-off form is smooth because `φ ∘ H` vanishes near `ℝ × ∂Ω`. Its exterior
derivative is `H^*(dω) = 0`, since `dω` is an `(n+1)`-form on `ℝⁿ`. Evaluating `dβ = 0` on
`(∂_t, ∂_1, …, ∂_n)` gives `∂_t (φ(H) det D_x H) = ∑_k ± ∂_{x_k}(…)`; the right side has compact
support in `x`, so its integral over `x` vanishes, and `t ↦ J(H_t, Ω)` is constant.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace QG.Brouwer

variable {n : ℕ}

/-- The bump function of Heinz's formula. -/
def bump (n : ℕ) : (Fin n → ℝ) → ℝ :=
  (⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : Fin n → ℝ)).normed volume

lemma contDiff_bump : ContDiff ℝ ∞ (bump n) :=
  ContDiffBump.contDiff_normed _

lemma integral_bump : ∫ x, bump n x = 1 :=
  ContDiffBump.integral_normed _

lemma bump_eq_zero {y : Fin n → ℝ} (hy : 1 / 2 ≤ ‖y‖) : bump n y = 0 := by
  have h := ContDiffBump.support_normed_eq
    (⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : Fin n → ℝ)) (μ := volume)
  rw [bump, ← Function.notMem_support, h]
  simpa using hy

/-- Heinz's integral `∫_Ω φ(F x) det DF(x) dx`. -/
def J (F : (Fin n → ℝ) → Fin n → ℝ) (Ω : Set (Fin n → ℝ)) : ℝ :=
  ∫ x in Ω, bump n (F x) * (fderiv ℝ F x).det

section Heinz

/-- The standard volume form `det` on `ℝⁿ`. -/
def vol (n : ℕ) : (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ℝ :=
  { (Pi.basisFun ℝ (Fin n)).det with
    cont := by
      have : ⇑(Pi.basisFun ℝ (Fin n)).det = fun v => Matrix.det (Matrix.of fun i j => v j i) := by
        ext v; rw [Module.Basis.det_apply]; rfl
      change Continuous (⇑(Pi.basisFun ℝ (Fin n)).det)
      rw [this]
      exact Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply i).comp (continuous_apply j)) }

lemma vol_apply (v : Fin n → Fin n → ℝ) : vol n v = (Pi.basisFun ℝ (Fin n)).det v := rfl

lemma vol_comp (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    vol n (fun k => L (Pi.single k 1)) = L.det := by
  have h := (Pi.basisFun ℝ (Fin n)).det_comp (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (Pi.basisFun ℝ (Fin n))
  rw [Module.Basis.det_self, mul_one] at h
  rw [vol_apply, ContinuousLinearMap.det, ← h]
  congr 1
  ext k
  simp

lemma form_succ_eq_zero (α : (Fin n → ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ) : α = 0 := by
  ext v
  apply α.toAlternatingMap.map_linearDependent
  intro hv
  have := hv.fintype_card_le_finrank
  simp at this

/-- The `n`-form `φ · vol` on `ℝⁿ`. -/
def omega (n : ℕ) (y : Fin n → ℝ) : (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ℝ := bump n y • vol n

/-- The pullback `H^*(φ · vol)`, an `n`-form on `ℝ × ℝⁿ`. -/
def beta (H : ℝ × (Fin n → ℝ) → Fin n → ℝ) (q : ℝ × (Fin n → ℝ)) :
    (ℝ × (Fin n → ℝ)) [⋀^Fin n]→L[ℝ] ℝ :=
  (omega n (H q)).compContinuousLinearMap (fderiv ℝ H q)

open Classical in
/-- `beta` cut off to `0` outside `ℝ × Ω`. -/
def betaC (H : ℝ × (Fin n → ℝ) → Fin n → ℝ) (Ω : Set (Fin n → ℝ)) (q : ℝ × (Fin n → ℝ)) :
    (ℝ × (Fin n → ℝ)) [⋀^Fin n]→L[ℝ] ℝ :=
  if q.2 ∈ Ω then beta H q else 0

variable {H : ℝ × (Fin n → ℝ) → Fin n → ℝ} {Ω : Set (Fin n → ℝ)}

lemma beta_apply (q : ℝ × (Fin n → ℝ)) (u : Fin n → ℝ × (Fin n → ℝ)) :
    beta H q u = bump n (H q) * vol n (fun i => fderiv ℝ H q (u i)) := by
  simp [beta, omega, Function.comp_def]

lemma contDiff_beta_apply (hH : ContDiff ℝ ∞ H) (u : Fin n → ℝ × (Fin n → ℝ)) :
    ContDiff ℝ ∞ (fun q => beta H q u) := by
  simp_rw [beta_apply]
  refine (contDiff_bump.comp hH).mul ?_
  exact (vol n).toContinuousMultilinearMap.contDiff.comp
    (contDiff_pi.2 fun i => (hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

lemma differentiable_beta (hH : ContDiff ℝ ∞ H) : Differentiable ℝ (beta H) := by
  intro q
  have h1 : DifferentiableAt ℝ (fun q => omega n (H q)) q :=
    (((contDiff_bump.differentiable (by simp)).comp (hH.differentiable (by simp))).smul_const
      (vol n)) q
  have h2 : DifferentiableAt ℝ (fderiv ℝ H) q :=
    (hH.fderiv_right (m := ∞) (by simp)).differentiable (by simp) q
  exact (h1.hasFDerivAt.continuousAlternatingMapCompContinuousLinearMap h2.hasFDerivAt).differentiableAt

lemma beta_eq_zero {q : ℝ × (Fin n → ℝ)} (hq : 1 / 2 ≤ ‖H q‖) : beta H q = 0 := by
  ext u; simp [beta, omega, bump_eq_zero hq]

lemma betaC_eventually (hH : ContDiff ℝ ∞ H) (hΩ : IsOpen Ω)
    (hfr : ∀ t, ∀ x ∈ frontier Ω, 1 ≤ ‖H (t, x)‖) (q : ℝ × (Fin n → ℝ)) :
    betaC H Ω =ᶠ[𝓝 q] beta H ∨ betaC H Ω =ᶠ[𝓝 q] 0 := by
  by_cases hq : q.2 ∈ closure Ω
  · left
    by_cases hq' : q.2 ∈ Ω
    · filter_upwards [(hΩ.preimage continuous_snd).mem_nhds hq'] with p hp
      simp [betaC, show p.2 ∈ Ω from hp]
    · have hf : q.2 ∈ frontier Ω := by rw [frontier, hΩ.interior_eq]; exact ⟨hq, hq'⟩
      have h1 := hfr q.1 q.2 hf
      have hU : IsOpen {p : ℝ × (Fin n → ℝ) | 1 / 2 < ‖H p‖} :=
        isOpen_lt continuous_const hH.continuous.norm
      filter_upwards [hU.mem_nhds (show 1 / 2 < ‖H q‖ by linarith)] with p hp
      have : beta H p = 0 := beta_eq_zero (le_of_lt hp)
      simp [betaC, this]
  · right
    filter_upwards [(isClosed_closure.isOpen_compl.preimage continuous_snd).mem_nhds hq] with p hp
    have : p.2 ∉ Ω := fun h => hp (subset_closure h)
    simp [betaC, this]

lemma contDiff_betaC_apply (hH : ContDiff ℝ ∞ H) (hΩ : IsOpen Ω)
    (hfr : ∀ t, ∀ x ∈ frontier Ω, 1 ≤ ‖H (t, x)‖) (u : Fin n → ℝ × (Fin n → ℝ)) :
    ContDiff ℝ ∞ (fun q => betaC H Ω q u) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  rcases betaC_eventually hH hΩ hfr q with h | h
  · exact (contDiff_beta_apply hH u).contDiffAt.congr_of_eventuallyEq (h.mono fun p hp => by simp [hp])
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (h.mono fun p hp => by simp [hp])

lemma differentiable_betaC (hH : ContDiff ℝ ∞ H) (hΩ : IsOpen Ω)
    (hfr : ∀ t, ∀ x ∈ frontier Ω, 1 ≤ ‖H (t, x)‖) : Differentiable ℝ (betaC H Ω) := by
  intro q
  rcases betaC_eventually hH hΩ hfr q with h | h
  · exact (differentiable_beta hH q).congr_of_eventuallyEq h
  · exact (differentiableAt_const _).congr_of_eventuallyEq h

lemma extDeriv_zero' (q : ℝ × (Fin n → ℝ)) :
    extDeriv (0 : ℝ × (Fin n → ℝ) → (ℝ × (Fin n → ℝ)) [⋀^Fin n]→L[ℝ] ℝ) q = 0 := by
  have := extDeriv_smul (x := q) (0 : ℝ) (0 : ℝ × (Fin n → ℝ) → (ℝ × (Fin n → ℝ)) [⋀^Fin n]→L[ℝ] ℝ)
  simpa using this

lemma extDeriv_betaC (hH : ContDiff ℝ ∞ H) (hΩ : IsOpen Ω)
    (hfr : ∀ t, ∀ x ∈ frontier Ω, 1 ≤ ‖H (t, x)‖) (q : ℝ × (Fin n → ℝ)) :
    extDeriv (betaC H Ω) q = 0 := by
  rcases betaC_eventually hH hΩ hfr q with h | h
  · rw [h.extDeriv_eq]
    have hω : DifferentiableAt ℝ (omega n) (H q) :=
      ((contDiff_bump.differentiable (by simp)).smul_const (vol n)) (H q)
    change extDeriv (fun q => (omega n (H q)).compContinuousLinearMap (fderiv ℝ H q)) q = 0
    rw [extDeriv_pullback hω hH.contDiffAt (r := ∞) (by simp),
      form_succ_eq_zero (extDeriv (omega n) (H q))]
    ext u; simp
  · rw [h.extDeriv_eq, extDeriv_zero']

/-- The test vectors `(∂_t, ∂_1, …, ∂_n)` on `ℝ × ℝⁿ`. -/
def tv (n : ℕ) : Fin (n + 1) → ℝ × (Fin n → ℝ) :=
  Fin.cons ((1 : ℝ), (0 : Fin n → ℝ)) (fun k => ((0 : ℝ), Pi.single k 1))

@[simp] lemma tv_zero : tv n 0 = ((1 : ℝ), 0) := rfl

@[simp] lemma tv_succ (k : Fin n) : tv n k.succ = ((0 : ℝ), Pi.single k 1) := rfl

@[simp] lemma removeNth_zero_tv : Fin.removeNth 0 (tv n) = fun k => ((0 : ℝ), Pi.single k 1) := by
  rw [Fin.removeNth_zero]; rfl

lemma key_identity (hH : ContDiff ℝ ∞ H) (hΩ : IsOpen Ω)
    (hfr : ∀ t, ∀ x ∈ frontier Ω, 1 ≤ ‖H (t, x)‖) (q : ℝ × (Fin n → ℝ)) :
    fderiv ℝ (fun p => betaC H Ω p (fun k => ((0 : ℝ), Pi.single k 1))) q ((1 : ℝ), 0) =
      -∑ k : Fin n, (-1 : ℝ) ^ (k.val + 1) *
        fderiv ℝ (fun p => betaC H Ω p (k.succ.removeNth (tv n))) q ((0 : ℝ), Pi.single k 1) := by
  have h := extDeriv_apply (differentiable_betaC hH hΩ hfr q) (tv n)
  rw [extDeriv_betaC hH hΩ hfr q, Fin.sum_univ_succ] at h
  simp only [FunLike.coe_zero, Pi.zero_apply, removeNth_zero_tv, tv_zero,
    tv_succ, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma fderiv_slice {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ × (Fin n → ℝ) → G} {t : ℝ} {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f (t, x)) :
    fderiv ℝ (fun y => f (t, y)) x = (fderiv ℝ f (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ _) :=
  (hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv

lemma integral_fderiv_eq_zero {u : (Fin n → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (v : Fin n → ℝ) :
    Integrable (fun x => fderiv ℝ u x v) ∧ ∫ x, fderiv ℝ u x v = 0 := by
  have hi : Integrable (fun x => fderiv ℝ u x v) :=
    ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  refine ⟨hi, ?_⟩
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ => (1 : ℝ)) (g := u) (v := v) (by simp) (by simpa using hi)
    (by simpa using hu.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => differentiableAt_const _) (fun x _ => hu.differentiable one_ne_zero x)
  simpa using this

lemma slice_eq_J (hH : ContDiff ℝ ∞ H) (hΩ : IsOpen Ω) (t : ℝ) :
    ∫ x, betaC H Ω (t, x) (fun k => ((0 : ℝ), Pi.single k 1)) = J (fun x => H (t, x)) Ω := by
  rw [J, ← integral_indicator hΩ.measurableSet]
  congr 1
  ext x
  by_cases hx : x ∈ Ω
  · rw [indicator_of_mem hx, fderiv_slice ((hH.differentiable (by simp)) _), ← vol_comp]
    simp [betaC, hx, beta_apply]
  · simp [betaC, hx]

theorem J_homotopy_aux (hH : ContDiff ℝ ∞ H) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hfr : ∀ t, ∀ x ∈ frontier Ω, 1 ≤ ‖H (t, x)‖) :
    J (fun x => H (0, x)) Ω = J (fun x => H (1, x)) Ω := by
  obtain ⟨g, hg_def⟩ : ∃ g : ℝ × (Fin n → ℝ) → ℝ,
      g = fun p => betaC H Ω p (fun k => ((0 : ℝ), Pi.single k 1)) := ⟨_, rfl⟩
  have hg : ContDiff ℝ ∞ g := hg_def ▸ contDiff_betaC_apply hH hΩ hfr _
  have hz : ∀ (u : Fin n → ℝ × (Fin n → ℝ)) (p : ℝ × (Fin n → ℝ)), p.2 ∉ Ω →
      betaC H Ω p u = 0 := by
    intro u p hp; simp [betaC, hp]
  have hK : IsCompact (closure Ω) := hb.isCompact_closure
  have hz' : ∀ p : ℝ × (Fin n → ℝ), p.2 ∉ closure Ω → fderiv ℝ g p = 0 := by
    intro p hp
    have : g =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(isClosed_closure.isOpen_compl.preimage continuous_snd).mem_nhds hp]
        with p' hp'
      rw [hg_def]
      exact hz _ p' (fun h => hp' (subset_closure h))
    rw [this.fderiv_eq]; simp
  have hslice : ∀ t : ℝ, Continuous fun x : Fin n → ℝ => (t, x) :=
    fun t => continuous_const.prodMk continuous_id
  have hF'c : Continuous fun p : ℝ × (Fin n → ℝ) => fderiv ℝ g p ((1 : ℝ), 0) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hderiv : ∀ t, HasDerivAt (fun s => ∫ x, g (s, x)) 0 t := by
    intro t
    obtain ⟨C, hC⟩ :=
      ((isCompact_closedBall t 1).prod hK).exists_bound_of_continuousOn hF'c.continuousOn
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun s x => g (s, x)) (F' := fun s x => fderiv ℝ g (s, x) ((1 : ℝ), 0)) (x₀ := t) (bound := (closure Ω).indicator fun _ => C)
      (ball_mem_nhds t one_pos)
      (Eventually.of_forall fun s => (hg.continuous.comp (hslice s)).aestronglyMeasurable)
      ((hg.continuous.comp (hslice t)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hK fun x hx => by
          rw [hg_def]; exact hz _ _ fun h => hx (subset_closure h)))
      (hF'c.comp (hslice t)).aestronglyMeasurable
      (Eventually.of_forall fun x s hs => by
        by_cases hx : x ∈ closure Ω
        · rw [indicator_of_mem hx]
          exact hC (s, x) ⟨ball_subset_closedBall hs, hx⟩
        · rw [indicator_of_notMem hx]
          simp [hz' (s, x) hx])
      ((continuousOn_const.integrableOn_compact hK).integrable_indicator
        isClosed_closure.measurableSet)
      (Eventually.of_forall fun x s _ => by
        have := ((hg.differentiable (by simp)) (s, x)).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
        exact this)
    convert h.2 using 1
    have hint : ∀ x, fderiv ℝ g (t, x) ((1 : ℝ), 0) = -∑ k : Fin n, (-1 : ℝ) ^ (k.val + 1) *
        fderiv ℝ (fun y => betaC H Ω (t, y) (k.succ.removeNth (tv n))) x (Pi.single k 1) := by
      intro x
      rw [hg_def, key_identity hH hΩ hfr (t, x)]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [fderiv_slice ((contDiff_betaC_apply hH hΩ hfr _).differentiable (by simp) _)]
      rfl
    have hu : ∀ k : Fin n, Integrable (fun x =>
          fderiv ℝ (fun y => betaC H Ω (t, y) (k.succ.removeNth (tv n))) x (Pi.single k 1)) ∧
        ∫ x, fderiv ℝ (fun y => betaC H Ω (t, y) (k.succ.removeNth (tv n))) x (Pi.single k 1)
          = 0 := fun k =>
      integral_fderiv_eq_zero
        (((contDiff_betaC_apply hH hΩ hfr _).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp))
        (HasCompactSupport.intro hK fun x hx => hz _ _ fun h => hx (subset_closure h)) _
    simp_rw [hint]
    rw [integral_neg, integral_finsetSum _ fun k _ => (hu k).1.const_mul _]
    simp [integral_const_mul, (hu _).2]
  have hconst := is_const_of_deriv_eq_zero (f := fun s => ∫ x, g (s, x))
    (fun t => (hderiv t).differentiableAt) (fun t => (hderiv t).deriv) 0 1
  rw [← slice_eq_J hH hΩ 0, ← slice_eq_J hH hΩ 1]
  rw [hg_def] at hconst
  exact hconst

end Heinz

/-- **Smooth homotopy invariance** of Heinz's integral. -/
theorem J_homotopy {H : ℝ × (Fin n → ℝ) → Fin n → ℝ} (hH : ContDiff ℝ ∞ H)
    {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hfr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, 1 ≤ ‖H (t, x)‖) :
    J (fun x => H (0, x)) Ω = J (fun x => H (1, x)) Ω := by
  have hH' : ContDiff ℝ ∞ (fun p : ℝ × (Fin n → ℝ) => H (Real.smoothTransition p.1, p.2)) :=
    hH.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have h := J_homotopy_aux hH' hΩ hb fun t x hx =>
    hfr _ ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩ x hx
  simpa [Real.smoothTransition.zero, Real.smoothTransition.one] using h

end QG.Brouwer
