import QuittingGames.Brouwer.Core
import QuittingGames.Brouwer.Approx

/-!
# Brouwer degree, part 3: the degree of continuous maps and its three properties

* `dsm g Ω = J (c • g) Ω` for smooth `g` and any `c > 0` with `‖c • g‖ ≥ 1` on `∂Ω` (`dsm_eq`).
* `deg f Ω = dsm g Ω` for any smooth `g` with `‖g - f‖ < ‖f‖` on `∂Ω` (`deg_eq`); such `g` exist when
  `f` is continuous and nonzero on the compact set `∂Ω`.
* `deg_normalization`, `deg_additivity`, `deg_homotopy`: the three properties of
  `QG.DegreeTheory`, for admissible data.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace QG.Brouwer

variable {n : ℕ}

lemma isCompact_frontier_of_isBounded {Ω : Set (Fin n → ℝ)} (hb : Bornology.IsBounded Ω) :
    IsCompact (frontier Ω) :=
  hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

lemma one_le_norm_smul_iff {c : ℝ} (hc : 0 < c) (v : Fin n → ℝ) :
    1 ≤ ‖c • v‖ ↔ 1 ≤ c * ‖v‖ := by
  rw [norm_smul, Real.norm_of_nonneg hc.le]

open Classical in
/-- Degree of a smooth map: `J (c • g) Ω` for a scale `c > 0` with `‖c • g‖ ≥ 1` on `∂Ω`. -/
def dsm (g : (Fin n → ℝ) → Fin n → ℝ) (Ω : Set (Fin n → ℝ)) : ℝ :=
  if h : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ frontier Ω, 1 ≤ ‖c • g x‖ then J (h.choose • g) Ω else 0

theorem dsm_eq {g : (Fin n → ℝ) → Fin n → ℝ} (hg : ContDiff ℝ ∞ g) {Ω : Set (Fin n → ℝ)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {c : ℝ} (hc : 0 < c)
    (hcg : ∀ x ∈ frontier Ω, 1 ≤ ‖c • g x‖) : dsm g Ω = J (c • g) Ω := by
  have hex : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ frontier Ω, 1 ≤ ‖c • g x‖ := ⟨c, hc, hcg⟩
  rw [dsm, dite_eq_left hex]
  obtain ⟨hc', hc'g⟩ := hex.choose_spec
  set c' := hex.choose
  let H : ℝ × (Fin n → ℝ) → Fin n → ℝ := fun p => ((1 - p.1) * c' + p.1 * c) • g p.2
  have hH : ContDiff ℝ ∞ H :=
    (((contDiff_const.sub contDiff_fst).mul contDiff_const).add
      (contDiff_fst.mul contDiff_const)).smul (hg.comp contDiff_snd)
  have hfr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, 1 ≤ ‖H (t, x)‖ := by
    intro t ht x hx
    have h1 := (one_le_norm_smul_iff hc' _).1 (hc'g x hx)
    have h2 := (one_le_norm_smul_iff hc _).1 (hcg x hx)
    have hA := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ht.2)
    have hB := mul_le_mul_of_nonneg_left h2 ht.1
    have hpos : 0 ≤ (1 - t) * c' + t * c := by
      have := mul_nonneg (sub_nonneg.2 ht.2) hc'.le
      have := mul_nonneg ht.1 hc.le
      linarith
    simp only [H]
    rw [norm_smul, Real.norm_of_nonneg hpos]
    nlinarith
  have := J_homotopy hH hΩ hb hfr
  convert this using 2 <;> funext x <;> simp [H]

/-- `g` is a smooth map that is close to `f` on `∂Ω`, relative to `‖f‖`. -/
def GoodApprox (f g : (Fin n → ℝ) → Fin n → ℝ) (Ω : Set (Fin n → ℝ)) : Prop :=
  ContDiff ℝ ∞ g ∧ ∀ x ∈ frontier Ω, ‖g x - f x‖ < ‖f x‖

open Classical in
/-- The degree of `f` on `Ω` (target value `0`); `0` if there is no good approximation. -/
def deg (f : (Fin n → ℝ) → Fin n → ℝ) (Ω : Set (Fin n → ℝ)) : ℝ :=
  if h : ∃ g, GoodApprox f g Ω then dsm h.choose Ω else 0

theorem deg_eq {f g : (Fin n → ℝ) → Fin n → ℝ} {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hfg : GoodApprox f g Ω) : deg f Ω = dsm g Ω := by
  have hex : ∃ g, GoodApprox f g Ω := ⟨g, hfg⟩
  rw [deg, dite_eq_left hex]
  obtain ⟨hg'c, hg'f⟩ := hex.choose_spec
  set g' := hex.choose
  obtain ⟨hgc, hgf⟩ := hfg
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ frontier Ω) :=
    isCompact_Icc.prod (isCompact_frontier_of_isBounded hb)
  let F : ℝ × (Fin n → ℝ) → Fin n → ℝ := fun p => (1 - p.1) • g' p.2 + p.1 • g p.2
  have hFc : ContDiff ℝ ∞ F :=
    ((contDiff_const.sub contDiff_fst).smul (hg'c.comp contDiff_snd)).add
      (contDiff_fst.smul (hgc.comp contDiff_snd))
  have hF0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ frontier Ω, F p ≠ 0 := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩ h0
    have hmem : (1 - t) • g' x + t • g x ∈ ball (f x) ‖f x‖ :=
      convex_ball (f x) ‖f x‖ (by rw [mem_ball, dist_eq_norm]; exact hg'f x hx)
        (by rw [mem_ball, dist_eq_norm]; exact hgf x hx) (sub_nonneg.2 ht.2) ht.1 (by ring)
    have h0' : (1 - t) • g' x + t • g x = 0 := h0
    rw [h0', mem_ball, dist_eq_norm, zero_sub, norm_neg] at hmem
    exact lt_irrefl _ hmem
  obtain ⟨m, hm, hmF⟩ := exists_pos_le_norm hK hFc.continuous.continuousOn hF0
  have hc : (0 : ℝ) < 1 / m := by positivity
  have hcF : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ frontier Ω, 1 ≤ ‖(1 / m) • F p‖ := by
    intro p hp
    rw [one_le_norm_smul_iff hc, one_div, ← div_eq_inv_mul, le_div_iff₀ hm, one_mul]
    exact hmF p hp
  have h0 : ∀ x ∈ frontier Ω, 1 ≤ ‖(1 / m) • g' x‖ := fun x hx => by
    simpa [F] using hcF (0, x) ⟨left_mem_Icc.2 zero_le_one, hx⟩
  have h1 : ∀ x ∈ frontier Ω, 1 ≤ ‖(1 / m) • g x‖ := fun x hx => by
    simpa [F] using hcF (1, x) ⟨right_mem_Icc.2 zero_le_one, hx⟩
  rw [dsm_eq hg'c hΩ hb hc h0, dsm_eq hgc hΩ hb hc h1]
  have := J_homotopy (H := fun p => (1 / m) • F p) (hFc.const_smul (1 / m)) hΩ hb
    (fun t ht x hx => hcF (t, x) ⟨ht, hx⟩)
  convert this using 2 <;> funext x <;> simp [F]

theorem deg_normalization (Ω : Set (Fin n → ℝ)) (y : Fin n → ℝ) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hy : y ∈ Ω) : deg (fun z => z - y) Ω = 1 := by
  have hnotin : ∀ x ∈ frontier Ω, x ∉ Ω := fun x hx => by
    rw [hΩ.frontier_eq] at hx; exact hx.2
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ y hy
  have hfar : ∀ x, x ∉ Ω → r ≤ ‖x - y‖ := fun x hx => by
    by_contra h
    exact hx (hrΩ (by rw [mem_ball, dist_eq_norm]; exact not_le.1 h))
  have hsm : ContDiff ℝ ∞ (fun z : Fin n → ℝ => z - y) := contDiff_id.sub contDiff_const
  have hga : GoodApprox (fun z => z - y) (fun z => z - y) Ω := ⟨hsm, fun x hx => by
    simp only [sub_self, norm_zero]
    exact lt_of_lt_of_le hr (hfar x (hnotin x hx))⟩
  have hc : (0 : ℝ) < 1 / r := by positivity
  have hcfar : ∀ x, x ∉ Ω → 1 ≤ ‖(1 / r) • (x - y)‖ := fun x hx => by
    rw [one_le_norm_smul_iff hc, one_div, ← div_eq_inv_mul, le_div_iff₀ hr, one_mul]
    exact hfar x hx
  rw [deg_eq hΩ hb hga, dsm_eq hsm hΩ hb hc (fun x hx => hcfar x (hnotin x hx))]
  set c := 1 / r with hcdef
  have hder : ∀ x, fderiv ℝ (c • fun z : Fin n → ℝ => z - y) x =
      c • ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    intro x
    have : HasFDerivAt (fun z : Fin n → ℝ => c • (z - y))
        (c • ContinuousLinearMap.id ℝ (Fin n → ℝ)) x :=
      ((hasFDerivAt_id x).sub_const y).const_smul c
    exact this.fderiv
  have hdet : (c • ContinuousLinearMap.id ℝ (Fin n → ℝ)).det = c ^ n := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
      LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun ℝ, mul_one]
  unfold J
  simp_rw [hder, hdet, Pi.smul_apply]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [bump_eq_zero (le_trans (by norm_num) (hcfar x hx)), zero_mul])]
  rw [integral_mul_const, integral_sub_right_eq_self (fun x => bump n (c • x)) y,
    Measure.integral_comp_smul, Module.finrank_fin_fun ℝ, integral_bump, smul_eq_mul, mul_one,
    abs_of_pos (inv_pos.2 (pow_pos hc n)), inv_mul_cancel₀ (pow_pos hc n).ne']

theorem deg_additivity (f : (Fin n → ℝ) → Fin n → ℝ) (Ω Ω₁ Ω₂ : Set (Fin n → ℝ)) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hf : ContinuousOn f (closure Ω)) (h₁ : IsOpen Ω₁)
    (h₂ : IsOpen Ω₂) (s₁ : Ω₁ ⊆ Ω) (s₂ : Ω₂ ⊆ Ω) (hd : Disjoint Ω₁ Ω₂)
    (hz : ∀ z ∈ closure Ω \ (Ω₁ ∪ Ω₂), f z ≠ 0) : deg f Ω = deg f Ω₁ + deg f Ω₂ := by
  set Z := closure Ω \ (Ω₁ ∪ Ω₂) with hZdef
  have hZc : IsCompact Z :=
    hb.isCompact_closure.of_isClosed_subset (isClosed_closure.sdiff (h₁.union h₂)) sdiff_subset
  have hfZ : ContinuousOn f Z := hf.mono sdiff_subset
  obtain ⟨m, hm, hmf⟩ := exists_pos_le_norm hZc hfZ hz
  obtain ⟨g, hg, hgf⟩ := exists_contDiff_approx hZc.isClosed hfZ (half_pos hm)
  have hgZ : ∀ x ∈ Z, m / 2 ≤ ‖g x‖ := fun x hx => by
    have h1 := hmf x hx
    have h2 := hgf x hx
    have h3 := norm_sub_norm_le (f x) (g x)
    rw [norm_sub_rev] at h3
    linarith
  have hfrΩ : frontier Ω ⊆ Z := by
    rw [hΩ.frontier_eq]; exact sdiff_subset_sdiff_right (union_subset s₁ s₂)
  have hfr1 : frontier Ω₁ ⊆ Z := by
    rw [h₁.frontier_eq]
    rintro x ⟨hxc, hx1⟩
    refine ⟨closure_mono s₁ hxc, ?_⟩
    rintro (h | h)
    · exact hx1 h
    · exact Set.disjoint_left.1 (hd.closure_left h₂) hxc h
  have hfr2 : frontier Ω₂ ⊆ Z := by
    rw [h₂.frontier_eq]
    rintro x ⟨hxc, hx2⟩
    refine ⟨closure_mono s₂ hxc, ?_⟩
    rintro (h | h)
    · exact Set.disjoint_left.1 (hd.symm.closure_left h₁) hxc h
    · exact hx2 h
  have hga : ∀ S : Set (Fin n → ℝ), frontier S ⊆ Z → GoodApprox f g S := fun S hS =>
    ⟨hg, fun x hx => (hgf x (hS hx)).trans_le ((half_le_self hm.le).trans (hmf x (hS hx)))⟩
  have hc : (0 : ℝ) < 2 / m := by positivity
  have hcZ : ∀ x ∈ Z, 1 ≤ ‖(2 / m) • g x‖ := fun x hx => by
    rw [one_le_norm_smul_iff hc, div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith [hgZ x hx]
  rw [deg_eq hΩ hb (hga _ hfrΩ), deg_eq h₁ (hb.subset s₁) (hga _ hfr1),
    deg_eq h₂ (hb.subset s₂) (hga _ hfr2), dsm_eq hg hΩ hb hc (fun x hx => hcZ x (hfrΩ hx)),
    dsm_eq hg h₁ (hb.subset s₁) hc (fun x hx => hcZ x (hfr1 hx)),
    dsm_eq hg h₂ (hb.subset s₂) hc (fun x hx => hcZ x (hfr2 hx))]
  have hG : ContDiff ℝ ∞ ((2 / m) • g) := contDiff_const.smul hg
  have hI : Continuous (fun x => bump n (((2 / m) • g) x) * (fderiv ℝ ((2 / m) • g) x).det) :=
    (contDiff_bump.continuous.comp hG.continuous).mul
      (ContinuousLinearMap.continuous_det.comp (hG.continuous_fderiv (by simp)))
  have hint : ∀ S ⊆ Ω, IntegrableOn
      (fun x => bump n (((2 / m) • g) x) * (fderiv ℝ ((2 / m) • g) x).det) S :=
    fun S hS => (hI.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set
      (hS.trans subset_closure)
  unfold J
  rw [← setIntegral_union hd h₂.measurableSet (hint _ s₁) (hint _ s₂)]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet
    (union_subset s₁ s₂) (fun x hx => ?_)
  rw [bump_eq_zero (y := ((2 / m) • g) x) (le_trans (by norm_num) (hcZ x ⟨subset_closure hx.1, hx.2⟩)),
    zero_mul]

theorem deg_homotopy (h : ℝ → (Fin n → ℝ) → Fin n → ℝ) (Ω : Set (Fin n → ℝ)) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω)
    (hh : ContinuousOn (fun q : ℝ × (Fin n → ℝ) => h q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ closure Ω))
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ frontier Ω, h t z ≠ 0) : deg (h 0) Ω = deg (h 1) Ω := by
  set K := Icc (0 : ℝ) 1 ×ˢ frontier Ω with hKdef
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_frontier_of_isBounded hb)
  have hhK : ContinuousOn (fun q : ℝ × (Fin n → ℝ) => h q.1 q.2) K :=
    hh.mono (prod_mono subset_rfl frontier_subset_closure)
  have h0K : ∀ q ∈ K, h q.1 q.2 ≠ 0 := fun q hq => hz q.1 hq.1 q.2 hq.2
  obtain ⟨m, hm, hmh⟩ := exists_pos_le_norm hK hhK h0K
  obtain ⟨H, hH, hHh⟩ := exists_contDiff_approx hK.isClosed hhK (half_pos hm)
  have hc : (0 : ℝ) < 2 / m := by positivity
  have hHK : ∀ q ∈ K, 1 ≤ ‖(2 / m) • H q‖ := fun q hq => by
    have h1 := hmh q hq
    have h2 := hHh q hq
    have h3 := norm_sub_norm_le (h q.1 q.2) (H q)
    rw [norm_sub_rev] at h3
    rw [one_le_norm_smul_iff hc, div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith
  have hsm : ∀ t : ℝ, ContDiff ℝ ∞ (fun x => H (t, x)) := fun t =>
    hH.comp (contDiff_const.prodMk contDiff_id)
  have hga : ∀ t ∈ Icc (0 : ℝ) 1, GoodApprox (h t) (fun x => H (t, x)) Ω := fun t ht =>
    ⟨hsm t, fun x hx => (hHh (t, x) ⟨ht, hx⟩).trans_le
      ((half_le_self hm.le).trans (hmh (t, x) ⟨ht, hx⟩))⟩
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rw [deg_eq hΩ hb (hga 0 m0), deg_eq hΩ hb (hga 1 m1),
    dsm_eq (hsm 0) hΩ hb hc (fun x hx => hHK (0, x) ⟨m0, hx⟩),
    dsm_eq (hsm 1) hΩ hb hc (fun x hx => hHK (1, x) ⟨m1, hx⟩)]
  exact J_homotopy (H := fun q => (2 / m) • H q) (hH.const_smul (2 / m)) hΩ hb
    (fun t ht x hx => hHK (t, x) ⟨ht, hx⟩)

end QG.Brouwer
