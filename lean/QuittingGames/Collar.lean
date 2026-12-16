import QuittingGames.Interfaces

/-!
# Boundary collar (contract `CollarFact`)
Paper: Lemma 5.1 (Section 5) and Appendix A. The box is `K = ∏ [λ_i, B]` with `λ_i = μ_i - η`, so
the lower faces of `A = K ∩ ℝ_{≥0}^I` are at `max (λ_k, 0)`.
-/

open Finset

noncomputable section

namespace QG

variable {n : ℕ}

namespace CollarAux

open Set Filter Topology

/-- Unit vector. -/
def ev (k : Fin n) : Vec n := Pi.single k 1

theorem ev_apply (k j : Fin n) : ev k j = if j = k then 1 else 0 := by simp [ev, Pi.single_apply]
theorem norm_ev (k : Fin n) : ‖(ev k : Vec n)‖ = 1 := by simp [ev, Pi.norm_single]

theorem clm_apply_eq_sum (f : Vec n →L[ℝ] ℝ) (x : Vec n) : f x = ∑ k, x k * f (ev k) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← smul_eq_mul, ← map_smul]
  congr 1; ext l; simp [ev_apply, Pi.single_apply]

theorem clm_le (f : Vec n →L[ℝ] ℝ) (x : Vec n) : f x ≤ ‖f‖ * ‖x‖ :=
  (Real.le_norm_self _).trans (f.le_opNorm x)
theorem clm_sub_bound (f g : Vec n →L[ℝ] ℝ) (x : Vec n) : |f x - g x| ≤ ‖f - g‖ * ‖x‖ := by
  simpa [Real.norm_eq_abs] using (f - g).le_opNorm x
theorem coord_le_norm (x y : Vec n) (k : Fin n) : |x k - y k| ≤ ‖x - y‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) k
theorem norm_move (w b u : Vec n) {s : ℝ} (hs : 0 ≤ s) :
    ‖w + s • u - b‖ ≤ ‖w - b‖ + s * ‖u‖ := by
  rw [add_sub_right_comm]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hs])

/-- Mean value bound along a segment. -/
theorem seg_le (V : Vec n → ℝ) (hV : Differentiable ℝ V) (x u : Vec n) (a T : ℝ)
    (h : ∀ s ∈ Icc (0 : ℝ) T, fderiv ℝ V (x + s • u) u ≤ a) :
    ∀ s ∈ Icc (0 : ℝ) T, V (x + s • u) ≤ V x + a * s := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => V (x + s • u)) (fderiv ℝ V (x + s • u) u) s :=
    fun s => (hV (x + s • u)).hasFDerivAt.comp_hasDerivAt s
      ((((hasDerivAt_id s).smul_const u).const_add x).congr_deriv (by simp))
  intro s hs
  have := (convex_Icc (0 : ℝ) T).image_sub_le_mul_sub_of_deriv_le (f := fun s : ℝ => V (x + s • u))
    (C := a) (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [(hd s).deriv, interior_Icc] at *; exact h s (Set.Ioo_subset_Icc_self hs))
    0 ⟨le_rfl, hs.1.trans hs.2⟩ s hs hs.1
  simp at this
  linarith

variable (G : Game n) {η : ℝ}

theorem d0_le {x : Vec n} {i : Fin n} (hi : G.mu i ≤ 0) : G.d0 x ≤ x i :=
  ciInf_le (Set.finite_range (fun j : {i // G.mu i ≤ 0} => x j.val)).bddBelow ⟨i, hi⟩

theorem le_d0 (hZ : ∃ i, G.mu i ≤ 0) {x : Vec n} {c : ℝ} (h : ∀ i, G.mu i ≤ 0 → c ≤ x i) :
    c ≤ G.d0 x :=
  have ⟨i, hi⟩ := hZ
  have : Nonempty {i // G.mu i ≤ 0} := ⟨⟨i, hi⟩⟩
  le_ciInf fun j => h j.1 j.2

theorem d0_attained (hZ : ∃ i, G.mu i ≤ 0) (x : Vec n) :
    ∃ i, G.mu i ≤ 0 ∧ x i = G.d0 x := by
  obtain ⟨i, hi⟩ := hZ
  have : Nonempty {i // G.mu i ≤ 0} := ⟨⟨i, hi⟩⟩
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun j : {i // G.mu i ≤ 0} => x j.val)
  exact ⟨j.1, j.2, hj⟩

theorem lam_nonpos (hSh : G.Shift η) {k : Fin n} (hk : G.mu k ≤ 0) : G.mu k - η ≤ 0 := by
  linarith [hSh.pos]

theorem mem_Aset {x : Vec n} : x ∈ G.Aset η ↔ ∀ k, max (G.mu k - η) 0 ≤ x k ∧ x k ≤ G.B := by
  simp only [Game.Aset, Game.K, Set.mem_ofPred_eq, max_le_iff, forall_and]; tauto

/-- The conclusion of the collar lemma for a given point `w` and constant `c`. -/
def PathOK (η : ℝ) (V : Vec n → ℝ) (w : Vec n) (c : ℝ) : Prop :=
  ∃ (γ : ℝ → Vec n) (t₁ : ℝ), Continuous γ ∧ γ 0 = w ∧ γ 1 ∈ G.D0 η ∧ 0 ≤ t₁ ∧ t₁ < 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ G.Aset η) ∧
    (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < G.d0 (γ t)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, V (γ t) ≤ V w) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) t₁, G.d0 w / 2 ≤ G.d0 (γ t)) ∧
    (∀ t ∈ Set.Icc t₁ 1, V (γ t) ≤ V w - c * G.d0 w)

theorem PathOK.mono {V : Vec n → ℝ} {w : Vec n} {c c' : ℝ} (h : PathOK G η V w c) (hc : c' ≤ c)
    (hw : 0 ≤ G.d0 w) : PathOK G η V w c' := by
  obtain ⟨γ, t₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨γ, t₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun t ht => (h10 t ht).trans
    (by nlinarith)⟩

open Classical in
/-- The vector `v(b,i)` defined before Lemma 4.3. -/
def vv (b : Vec n) (i : Fin n) : Vec n := fun k =>
  if k = i then 0 else if G.mu k ≤ 0 ∧ b k = 0 then max (G.Rcol i k) 0 else G.Rcol i k - b k

theorem vv_self (b : Vec n) (i : Fin n) : vv G b i i = 0 := by simp [vv]

theorem vv_nonneg_of_J {b : Vec n} {i k : Fin n} (hk : G.mu k ≤ 0) (hb : b k = 0) :
    0 ≤ vv G b i k := by
  by_cases hki : k = i <;> simp [vv, hki, hk, hb]

theorem vv_nonneg_of_low (hO : G.OneShotFacts) (hSh : G.Shift η) {b : Vec n} {i k : Fin n}
    (hk : b k = max (G.mu k - η) 0) : 0 ≤ vv G b i k := by
  by_cases hki : k = i
  · subst hki; simp [vv_self]
  by_cases hJ : G.mu k ≤ 0 ∧ b k = 0
  · exact vv_nonneg_of_J G hJ.1 hJ.2
  have hmu : 0 < G.mu k := not_le.1 fun h => hJ ⟨h, by rw [hk, max_eq_right (lam_nonpos G hSh h)]⟩
  have h2 : G.mu k ≤ G.R k i := (le_max_iff.1 (hO.mu_le_max k i hki)).resolve_right (by linarith)
  have : vv G b i k = G.Rcol i k - b k := by simp [vv, hki, hJ]
  rw [this, hk, max_eq_left (sub_pos.2 (hSh.lt_mu k hmu)).le]
  have h3 : G.mu k ≤ G.Rcol i k := h2
  linarith [hSh.pos]

theorem vv_neg_of_top (hO : G.OneShotFacts) {b : Vec n} {i k : Fin n} (hbi : b i = 0)
    (hk : b k = G.B) : vv G b i k < 0 := by
  have hB := hO.B_ge_one
  by_cases hki : k = i
  · subst hki; linarith
  by_cases hJ : G.mu k ≤ 0 ∧ b k = 0
  · linarith [hJ.2]
  have : vv G b i k = G.Rcol i k - b k := by simp [vv, hki, hJ]
  have := (abs_le.1 (hO.r_bound {i} k)).2
  simp only [Game.Rcol] at *
  linarith

/-- Lemma 4.3(b), first part: if `b` has type 2, then `∇V(b) · v(b,i) ≤ -1`. -/
theorem typeB_grad (hO : G.OneShotFacts) (hS : G.SoloGrad η) (V : Vec n → ℝ) (hV : ContDiff ℝ 1 V)
    (hdrop : G.Drop η V) {b : Vec n} (hb : b ∈ G.Aset η) {i : Fin n} (hbi : b i = 0)
    (hnA : ∀ k, G.mu k ≤ 0 → b k = 0 → fderiv ℝ V b (ev k) ≤ 0) :
    fderiv ℝ V b (vv G b i) ≤ -1 := by
  have hsolo := hS.solo_grad V hV hdrop b hb i hbi
  set f := fderiv ℝ V b with hf
  have hfd : f (vv G b i - (G.Rcol i - b)) ≤ 0 := by
    rw [clm_apply_eq_sum]
    refine Finset.sum_nonpos fun k _ => ?_
    by_cases hki : k = i
    · subst hki
      simp [vv_self, Game.Rcol, hbi, hO.norm k]
    by_cases hJ : G.mu k ≤ 0 ∧ b k = 0
    · have h1 : 0 ≤ (vv G b i - (G.Rcol i - b)) k := by
        simp only [Pi.sub_apply, vv, hki, hJ, ite_false, and_self, ite_true]
        simp
      exact mul_nonpos_of_nonneg_of_nonpos h1 (hnA k hJ.1 hJ.2)
    · simp [vv, hki, hJ]
  have e1 : vv G b i = (vv G b i - (G.Rcol i - b)) + -(b - G.Rcol i) := by abel
  rw [e1, map_add, map_neg]
  linarith

theorem drop_apply (x : Vec n) (k j : Fin n) (s : ℝ) :
    (x + s • -ev k) j = if j = k then x k - s else x j := by
  by_cases hj : j = k <;> simp [ev_apply, hj, sub_eq_add_neg]

/-- Lowering a low coordinate `k` of `x ∈ A` by `s ≤ x k` stays in `A`; `d₀` stays above `x k - s`. -/
theorem drop_ok (hSh : G.Shift η) {x : Vec n} (hx : x ∈ G.Aset η) {k : Fin n} (hk : G.mu k ≤ 0) {s : ℝ}
    (hs : s ∈ Icc 0 (x k)) :
    x + s • -ev k ∈ G.Aset η ∧ ∀ c, c ≤ G.d0 x → c ≤ x k - s → c ≤ G.d0 (x + s • -ev k) := by
  rw [mem_Aset] at hx
  refine ⟨(mem_Aset G).2 fun j => ?_, fun c h1 h2 => le_d0 G ⟨k, hk⟩ fun j hj => ?_⟩
  · rw [drop_apply]
    split_ifs with hjk
    · subst hjk; rw [max_eq_right (lam_nonpos G hSh hk)]; exact ⟨by linarith [hs.2], by linarith [hs.1, (hx j).2]⟩
    · exact hx j
  · rw [drop_apply]
    split_ifs with hjk
    · exact h2
    · exact h1.trans (d0_le G hj)

/-- Appendix A, Claim A (type 1): lower coordinate `k`, where `∂_k V > 0` near `b`. -/
theorem typeA_path (hSh : G.Shift η) (V : Vec n → ℝ) (hV : ContDiff ℝ 1 V)
    {b : Vec n} {k : Fin n} (hk : G.mu k ≤ 0) (hbk : b k = 0)
    {D ρ : ℝ} (hD : 0 < D) (hDdef : fderiv ℝ V b (ev k) = D)
    (hρ : ∀ y, ‖y - b‖ < 2 * ρ → ‖fderiv ℝ V y - fderiv ℝ V b‖ ≤ D / 2)
    {w : Vec n} (hw : w ∈ G.Aset η) (hδ : 0 < G.d0 w) (hwb : ‖w - b‖ < ρ) :
    PathOK G η V w (D / 4) := by
  set δ := G.d0 w with hδdef
  have hak : δ ≤ w k := d0_le G hk
  set a := w k with ha
  have hapos : 0 < a := hδ.trans_le hak
  have harho : a < ρ := by
    have := coord_le_norm w b k
    rw [hbk, sub_zero, abs_of_pos hapos] at this
    linarith
  have hV1 := seg_le V (hV.differentiable one_ne_zero) w (-ev k) (-(D / 2)) a fun s hs => by
    have hy : ‖w + s • -ev k - b‖ < 2 * ρ := by
      have := norm_move w b (-ev k) hs.1
      rw [norm_neg, norm_ev] at this
      linarith [hs.2]
    have h2 := clm_sub_bound (fderiv ℝ V (w + s • -ev k)) (fderiv ℝ V b) (ev k)
    rw [norm_ev, mul_one, hDdef] at h2
    have := (abs_le.1 (h2.trans (hρ _ hy))).1
    rw [map_neg]; linarith
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, _ := fun t ht => drop_ok G hSh hw hk (s := t * a)
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hdiv : δ / (2 * a) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hdivpos : 0 < δ / (2 * a) := by positivity
  refine ⟨fun t => w + (t * a) • -ev k, 1 - δ / (2 * a), by fun_prop, by simp,
    ⟨(hd 1 ⟨zero_le_one, le_rfl⟩).1, k, hk,
      by show (w + (1 * a) • -ev k) k = 0; rw [drop_apply]; simp [ha]⟩, by linarith, by linarith,
    fun t ht => (hd t ht).1, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have h1 : 0 < (1 - t) * a := by nlinarith [ht.2]
    exact lt_of_lt_of_le (lt_min hδ h1) ((hd t ⟨ht.1, ht.2.le⟩).2 _ (min_le_left _ _)
      (by linarith [min_le_right δ ((1 - t) * a)]))
  · have := hV1 (t * a) ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    nlinarith [mul_nonneg (mul_nonneg ht.1 hapos.le) hD.le]
  · refine (hd t ⟨ht.1, by linarith [ht.2]⟩).2 _ (by linarith) ?_
    have : (1 - (1 - δ / (2 * a))) * a = δ / 2 := by field_simp; ring
    nlinarith [ht.2]
  · have h1 := hV1 (t * a) ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have h2 : δ / 2 ≤ a * t := by
      have : a * (1 - δ / (2 * a)) = a - δ / 2 := by field_simp
      nlinarith [ht.1]
    nlinarith

/-- Appendix A, Claim B (type 2): move along `v(b,i)`, then lower coordinate `i`. -/
theorem typeB_path (hO : G.OneShotFacts) (hSh : G.Shift η) (hZ : ∃ i, G.mu i ≤ 0) (V : Vec n → ℝ)
    (hV : ContDiff ℝ 1 V) {b : Vec n} (hb : b ∈ G.Aset η) {i : Fin n} (hi : G.mu i ≤ 0)
    (hbi : b i = 0) {ρ θ τ c : ℝ}
    (hR1 : ∀ k, (max (G.mu k - η) 0 < b k → max (G.mu k - η) 0 + 4 * ρ < b k) ∧
      (b k < G.B → b k + 4 * ρ < G.B))
    (hgrad : fderiv ℝ V b (vv G b i) ≤ -1)
    (hθ : θ * ‖vv G b i‖ ≤ 1 / 2) (hθ1 : θ ≤ 1)
    (hρ : ∀ y, ‖y - b‖ < 2 * ρ → ‖fderiv ℝ V y - fderiv ℝ V b‖ ≤ θ)
    (hτ : 0 < τ) (hτv : τ * ‖vv G b i‖ ≤ ρ / 2)
    {w : Vec n} (hw : w ∈ G.Aset η) (hwi : w i = G.d0 w) (hδ : 0 < G.d0 w)
    (hδρ : G.d0 w ≤ ρ / 2) (hδL : (‖fderiv ℝ V b‖ + 1) * G.d0 w ≤ τ / 4)
    (hc : c * G.d0 w ≤ τ / 4) (hwb : ‖w - b‖ < ρ) : PathOK G η V w c := by
  have hVd : Differentiable ℝ V := hV.differentiable one_ne_zero
  set δ := G.d0 w with hδdef
  set v := vv G b i with hv
  set L := ‖fderiv ℝ V b‖ + 1 with hL
  have hLpos : 0 < L := by positivity
  have hP1 : ∀ σ ∈ Icc (0 : ℝ) τ, ‖w + σ • v - b‖ < ρ + ρ / 2 := fun σ hσ => by
    have := norm_move w b v hσ.1
    nlinarith [hσ.2, norm_nonneg v]
  have hcoord1 : ∀ σ ∈ Icc (0 : ℝ) τ, ∀ k,
      (max (G.mu k - η) 0 ≤ (w + σ • v) k ∧ (w + σ • v) k ≤ G.B) ∧
      (G.mu k ≤ 0 → δ ≤ (w + σ • v) k) := by
    intro σ hσ k
    have hclose := abs_lt.1 (lt_of_le_of_lt (coord_le_norm (w + σ • v) b k)
      (by linarith [hP1 σ hσ] : ‖w + σ • v - b‖ < 2 * ρ))
    have hx : (w + σ • v) k = w k + σ * v k := by simp
    rw [hx] at hclose ⊢
    have hwk := (mem_Aset G).1 hw k
    have hbk := (mem_Aset G).1 hb k
    refine ⟨⟨?_, ?_⟩, fun hk => ?_⟩
    · by_cases h : b k = max (G.mu k - η) 0
      · have h1 : 0 ≤ v k := vv_nonneg_of_low G hO hSh h
        nlinarith [hσ.1]
      · linarith [(hR1 k).1 (lt_of_le_of_ne hbk.1 (Ne.symm h))]
    · by_cases h : b k = G.B
      · have h1 : v k < 0 := vv_neg_of_top G hO hbi h
        nlinarith [hσ.1]
      · linarith [(hR1 k).2 (lt_of_le_of_ne hbk.2 h)]
    · by_cases hb0 : b k = 0
      · have h1 : 0 ≤ v k := vv_nonneg_of_J G hk hb0
        nlinarith [hσ.1, d0_le G hk (x := w)]
      · have := (hR1 k).1 (by
          rw [max_eq_right (lam_nonpos G hSh hk)]
          exact lt_of_le_of_ne (by simpa [max_eq_right (lam_nonpos G hSh hk)] using hbk.1)
            (Ne.symm hb0))
        rw [max_eq_right (lam_nonpos G hSh hk)] at this
        linarith
  have hA1 : ∀ σ ∈ Icc (0 : ℝ) τ, w + σ • v ∈ G.Aset η := fun σ hσ =>
    (mem_Aset G).2 fun k => (hcoord1 σ hσ k).1
  have hd01 : ∀ σ ∈ Icc (0 : ℝ) τ, δ ≤ G.d0 (w + σ • v) := fun σ hσ =>
    le_d0 G hZ fun k hk => (hcoord1 σ hσ k).2 hk
  have hV1 : ∀ σ ∈ Icc (0 : ℝ) τ, V (w + σ • v) ≤ V w + (-1 / 2) * σ := by
    refine seg_le V hVd w v (-1 / 2) τ fun s hs => ?_
    have h2 := clm_sub_bound (fderiv ℝ V (w + s • v)) (fderiv ℝ V b) v
    have h3 := mul_le_mul_of_nonneg_right (hρ (w + s • v) (by linarith [hP1 s hs])) (norm_nonneg v)
    have := (abs_le.1 (h2.trans h3)).2
    linarith
  have hτmem : τ ∈ Icc (0 : ℝ) τ := ⟨hτ.le, le_rfl⟩
  have hw'i : (w + τ • v) i = δ := by simp [hwi, show v i = 0 from vv_self G b i]
  have hdr : ∀ s ∈ Icc (0 : ℝ) δ, w + τ • v + s • -ev i ∈ G.Aset η ∧
      δ - s ≤ G.d0 (w + τ • v + s • -ev i) := fun s hs => by
    have := drop_ok G hSh (hA1 τ hτmem) hi (s := s) (by rwa [hw'i])
    exact ⟨this.1, this.2 _ (by linarith [hd01 τ hτmem, hs.1]) (by rw [hw'i])⟩
  have hV2' : ∀ s ∈ Icc (0 : ℝ) δ, V (w + τ • v + s • -ev i) ≤ V w - τ / 4 := fun s hs => by
    have hV2 := seg_le V hVd (w + τ • v) (-ev i) L δ (fun s hs => by
      have hy : ‖w + τ • v + s • -ev i - b‖ < 2 * ρ := by
        have := norm_move (w + τ • v) b (-ev i) hs.1
        rw [norm_neg, norm_ev] at this
        linarith [hP1 τ hτmem, hs.2]
      have h3 := clm_le (fderiv ℝ V (w + τ • v + s • -ev i)) (-ev i)
      rw [norm_neg, norm_ev, mul_one] at h3
      linarith [hρ _ hy, norm_sub_norm_le (fderiv ℝ V (w + τ • v + s • -ev i)) (fderiv ℝ V b)])
      s hs
    nlinarith [hV1 τ hτmem, hs.2]
  set γ : ℝ → Vec n := fun t =>
    w + (min (2 * t) 1 * τ) • v + (max (2 * t - 1) 0 * δ) • -ev i with hγ
  have hγ1 : ∀ t, t ≤ 1 / 2 → γ t = w + (2 * t * τ) • v := fun t ht => by
    simp only [hγ]
    rw [min_eq_left (by linarith), max_eq_right (by linarith), zero_mul, zero_smul, add_zero]
  have hγ2 : ∀ t, 1 / 2 ≤ t → γ t = w + τ • v + ((2 * t - 1) * δ) • -ev i := fun t ht => by
    simp only [hγ]
    rw [min_eq_right (by linarith), max_eq_left (by linarith), one_mul]
  have hm1 : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ 1 / 2 → 2 * t * τ ∈ Icc (0 : ℝ) τ := fun t ht h =>
    ⟨by nlinarith [ht.1], by nlinarith⟩
  have hm2 : ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ t → (2 * t - 1) * δ ∈ Icc (0 : ℝ) δ := fun t ht h =>
    ⟨by nlinarith, by nlinarith [ht.2]⟩
  have key : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ G.Aset η ∧ (t < 1 → 0 < G.d0 (γ t)) ∧ V (γ t) ≤ V w := by
    intro t ht
    rcases le_total t (1 / 2) with h | h
    · have := hm1 t ht h
      rw [hγ1 t h]
      exact ⟨hA1 _ this, fun _ => hδ.trans_le (hd01 _ this), by linarith [hV1 _ this, this.1]⟩
    · have hm := hm2 t ht h
      rw [hγ2 t h]
      exact ⟨(hdr _ hm).1, fun h1 => by
        have := (hdr _ hm).2
        nlinarith [mul_pos (sub_pos.2 h1) hδ], by linarith [hV2' _ hm]⟩
  refine ⟨γ, 1 / 2, by fun_prop, by rw [hγ1 0 (by norm_num)]; simp,
    ⟨(key 1 ⟨zero_le_one, le_rfl⟩).1, i, hi, by
      rw [hγ2 1 (by norm_num), drop_apply]; norm_num [hw'i]⟩,
    by norm_num, by norm_num, fun t ht => (key t ht).1,
    fun t ht => (key t ⟨ht.1, ht.2.le⟩).2.1 ht.2, fun t ht => (key t ht).2.2,
    fun t ht => ?_, fun t ht => ?_⟩
  · have := hd01 _ (hm1 t ⟨ht.1, by linarith [ht.2]⟩ ht.2)
    rw [hγ1 t ht.2]; linarith
  · have := hV2' _ (hm2 t ⟨by linarith [ht.1], ht.2⟩ ht.1)
    rw [hγ2 t ht.1]; linarith

/-- The property proved on neighbourhoods of points of `D₀`. -/
def LocP (η : ℝ) (V : Vec n → ℝ) (U : Set (Vec n)) : Prop :=
  ∃ δ > 0, ∃ c > 0, ∀ w ∈ G.Aset η, ∀ i, G.mu i ≤ 0 → w i = G.d0 w → 0 < G.d0 w → G.d0 w ≤ δ →
    w + G.d0 w • -ev i ∈ U → PathOK G η V w c

theorem exists_small {P : ℝ → Prop} (h : ∀ᶠ ρ in 𝓝 (0 : ℝ), P ρ) : ∃ ρ > 0, P ρ :=
  let ⟨ρ, hP, hρ⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  ⟨ρ, hρ, hP⟩

theorem small_lt (x y : ℝ) : ∀ᶠ ρ in 𝓝 (0 : ℝ), x < y → x + 4 * ρ < y := by
  by_cases h : x < y
  · filter_upwards [eventually_lt_nhds (show (0 : ℝ) < (y - x) / 4 by linarith)] with ρ hρ _
    linarith
  · exact Eventually.of_forall fun ρ h' => absurd h' h

/-- `LocP` holds on a neighbourhood of every point `b ∈ D₀`. -/
theorem local_collar (hO : G.OneShotFacts) (hSh : G.Shift η) (hS : G.SoloGrad η) (hZ : ∃ i, G.mu i ≤ 0)
    (V : Vec n → ℝ) (hV : ContDiff ℝ 1 V) (hdrop : G.Drop η V) {b : Vec n} (hb : b ∈ G.D0 η) :
    ∃ U ∈ 𝓝 b, LocP G η V U := by
  have hbA : b ∈ G.Aset η := hb.1
  have hnear : ∀ ρ : ℝ, ∀ w i, w + G.d0 w • -ev i ∈ Metric.ball b (ρ / 2) → 0 ≤ G.d0 w →
      G.d0 w ≤ ρ / 2 → ‖w - b‖ < ρ := by
    intro ρ w i hm h0 hδ
    rw [Metric.mem_ball, dist_eq_norm] at hm
    have := norm_move (w + G.d0 w • -ev i) b (ev i) h0
    rw [norm_ev, mul_one, show w + G.d0 w • -ev i + G.d0 w • ev i = w by simp [smul_neg]] at this
    linarith
  have hcl : ∀ θ > 0, ∃ ε > 0, ∀ y, ‖y - b‖ < ε → ‖fderiv ℝ V y - fderiv ℝ V b‖ ≤ θ :=
    fun θ hθ => by
      obtain ⟨ε, hε, h⟩ := Metric.continuous_iff.1 (hV.continuous_fderiv one_ne_zero) b θ hθ
      exact ⟨ε, hε, fun y hy => by rw [← dist_eq_norm]; exact (h y (by rwa [dist_eq_norm])).le⟩
  by_cases hA : ∃ k, G.mu k ≤ 0 ∧ b k = 0 ∧ 0 < fderiv ℝ V b (ev k)
  · obtain ⟨k, hk, hbk, hD⟩ := hA
    obtain ⟨ε, hε, hεc⟩ := hcl (fderiv ℝ V b (ev k) / 2) (by linarith)
    refine ⟨Metric.ball b (ε / 2 / 2), Metric.ball_mem_nhds b (by positivity), ε / 2 / 2,
      by positivity, fderiv ℝ V b (ev k) / 4, by positivity, ?_⟩
    intro w hw i _ _ hδ hδρ hm
    exact typeA_path G hSh V hV hk hbk hD rfl (fun y hy => hεc y (by linarith)) hw hδ
      (hnear (ε / 2) w i hm hδ.le hδρ)
  push Not at hA
  obtain ⟨M₀, hM₀⟩ := (Set.finite_range fun j => ‖vv G b j‖).bddAbove
  set M := max M₀ 0 + 1 with hM
  have hMpos : 0 < M := by positivity
  have hvM : ∀ j, ‖vv G b j‖ ≤ M := fun j => by linarith [hM₀ ⟨j, rfl⟩, le_max_left M₀ 0]
  have hM1 : 1 ≤ M := by linarith [le_max_right M₀ 0]
  set κ := 1 / (2 * M) with hκdef
  have hκpos : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by rw [hκdef, div_le_one (by positivity)]; linarith
  have hκv : ∀ j, κ * ‖vv G b j‖ ≤ 1 / 2 := fun j =>
    calc _ ≤ κ * M := by gcongr; exact hvM j
      _ = 1 / 2 := by rw [hκdef]; field_simp
  obtain ⟨ε, hε, hεc⟩ := hcl κ hκpos
  obtain ⟨ρ, hρpos, h2ρ, hR1⟩ := exists_small (P := fun ρ => 2 * ρ < ε ∧ ∀ k,
      (max (G.mu k - η) 0 < b k → max (G.mu k - η) 0 + 4 * ρ < b k) ∧ (b k < G.B → b k + 4 * ρ < G.B))
    ((eventually_lt_nhds (show (0 : ℝ) < ε / 2 by positivity)).mono (fun ρ h => by linarith) |>.and
      (Filter.eventually_all.2 fun k => (small_lt _ _).and (small_lt _ _)))
  set τ := ρ * κ with hτdef
  have hτ : 0 < τ := by positivity
  set L := ‖fderiv ℝ V b‖ + 1 with hL
  have hLpos : 0 < L := by positivity
  set δb := min (ρ / 2) (τ / (4 * L)) with hδb
  have hδbpos : 0 < δb := lt_min (by positivity) (by positivity)
  refine ⟨Metric.ball b (ρ / 2), Metric.ball_mem_nhds b (by positivity), δb, hδbpos,
    τ / (4 * δb), by positivity, ?_⟩
  intro w hw i hi hwi hδ hδle hm
  have hδρ : G.d0 w ≤ ρ / 2 := hδle.trans (min_le_left _ _)
  have hδL : L * G.d0 w ≤ τ / 4 := by
    have h1 : G.d0 w ≤ τ / (4 * L) := hδle.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hc : τ / (4 * δb) * G.d0 w ≤ τ / 4 :=
    calc _ ≤ τ / (4 * δb) * δb := by gcongr
      _ = τ / 4 := by field_simp
  have hbi : b i = 0 := by
    have h1 := coord_le_norm (w + G.d0 w • -ev i) b i
    rw [Metric.mem_ball, dist_eq_norm] at hm
    have h2 : (w + G.d0 w • -ev i) i = 0 := by rw [drop_apply]; simp [hwi]
    have hbnn : 0 ≤ b i := le_trans (le_max_right _ _) ((mem_Aset G).1 hbA i).1
    refine (hbnn.eq_or_lt.resolve_right fun hlt => ?_).symm
    have := (hR1 i).1 (by rwa [max_eq_right (lam_nonpos G hSh hi)])
    rw [h2, zero_sub, abs_neg, abs_of_nonneg hbnn] at h1
    rw [max_eq_right (lam_nonpos G hSh hi)] at this
    linarith
  exact typeB_path G hO hSh hZ V hV hbA hi hbi hR1 (typeB_grad G hO hS V hV hdrop hbA hbi hA)
    (hκv i) hκ1 (fun y hy => hεc y (by linarith)) hτ (by nlinarith [hκv i]) hw hwi hδ hδρ hδL hc
    (hnear ρ w i hm hδ.le hδρ)

theorem D0_compact : IsCompact (G.D0 η) := by
  have : G.D0 η = (⋂ k, {w : Vec n | max (G.mu k - η) 0 ≤ w k ∧ w k ≤ G.B}) ∩
      ⋃ k, {w : Vec n | G.mu k ≤ 0 ∧ w k = 0} := by
    ext w; simp [Game.D0, mem_Aset]
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := G.B)).of_isClosed_subset
    ?_ fun w hw k _ => ⟨hw.1.2 k, ((mem_Aset G).1 hw.1 k).2⟩
  rw [this]
  exact (isClosed_iInter fun k => (isClosed_le continuous_const (continuous_apply k)).inter
    (isClosed_le (continuous_apply k) continuous_const)).inter (isClosed_iUnion_of_finite fun k =>
      isClosed_const.inter (isClosed_eq (continuous_apply k) continuous_const))

end CollarAux

theorem Game.collarFact (G : Game n) {η : ℝ} (hSh : G.Shift η) (hO : G.OneShotFacts)
    (hS : G.SoloGrad η)
    (hZ : ∃ i, G.mu i ≤ 0) (V : Vec n → ℝ) (hV : ContDiff ℝ 1 V) (hdrop : G.Drop η V) :
    G.CollarFact η V := by
  classical
  have hP : CollarAux.LocP G η V (G.D0 η) := by
    refine (CollarAux.D0_compact G).induction_on (p := CollarAux.LocP G η V) ?_ ?_ ?_ ?_
    · exact ⟨1, one_pos, 1, one_pos, fun w _ i _ _ _ _ hm => absurd hm (Set.notMem_empty _)⟩
    · rintro s t hst ⟨δ, hδ, c, hc, h⟩
      exact ⟨δ, hδ, c, hc, fun w hw i hi hwi h1 h2 hm => h w hw i hi hwi h1 h2 (hst hm)⟩
    · rintro s t ⟨δ, hδ, c, hc, h⟩ ⟨δ', hδ', c', hc', h'⟩
      refine ⟨min δ δ', lt_min hδ hδ', min c c', lt_min hc hc', fun w hw i hi hwi h1 h2 hm => ?_⟩
      rcases hm with hm | hm
      · exact CollarAux.PathOK.mono G (h w hw i hi hwi h1 (h2.trans (min_le_left _ _)) hm)
          (min_le_left _ _) h1.le
      · exact CollarAux.PathOK.mono G (h' w hw i hi hwi h1 (h2.trans (min_le_right _ _)) hm)
          (min_le_right _ _) h1.le
    · intro b hb
      obtain ⟨U, hU, hp⟩ := CollarAux.local_collar G hO hSh hS hZ V hV hdrop hb
      exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, hp⟩
  obtain ⟨δ, hδ, c, hc, hP⟩ := hP
  obtain ⟨ε, hε, hεμ⟩ := CollarAux.exists_small
    (P := fun ρ => ∀ k, 0 < G.mu k → 0 + 4 * ρ < G.mu k - η)
    (Filter.eventually_all.2 fun k => by
      by_cases hk : 0 < G.mu k
      · filter_upwards [CollarAux.small_lt 0 (G.mu k - η)] with ρ h _ using
          h (sub_pos.2 (hSh.lt_mu k hk))
      · exact Filter.Eventually.of_forall fun ρ h => absurd h hk)
  refine ⟨⟨min δ ε, c, lt_min hδ hε, hc,
    fun k hk => (min_le_right _ _).trans_lt (by linarith [hεμ k hk]), ?_⟩⟩
  intro w hw h0 hle
  obtain ⟨i, hi, hwi⟩ := CollarAux.d0_attained G hZ w
  refine hP w hw i hi hwi h0 (hle.trans (min_le_left _ _))
    ⟨(CollarAux.drop_ok G hSh hw hi ⟨h0.le, hwi.ge⟩).1, i, hi, by rw [CollarAux.drop_apply]; simp [hwi]⟩

end QG
