import QuittingGames.Interfaces

/-!
# Solo inequality and faces (contracts `SoloGrad`, `NoLocalMin`)
Paper: Section 4.2, Lemma 4.3 (solo inequality) and Lemma 4.4 (no local minimizer of `V` on `K`
in `F`).
The file keeps its name from an earlier version of the proof.
-/

open Finset

noncomputable section

namespace QG

variable {n : ℕ}

namespace LocalIndexAux

open Filter Topology

/-- One-sided difference quotients along a line converge to the directional derivative. -/
lemma tendsto_slope_line {V : Vec n → ℝ} {g : Vec n →L[ℝ] ℝ} {w : Vec n} (hV : HasFDerivAt V g w)
    (d : Vec n) :
    Tendsto (fun τ : ℝ => (V (w + τ • d) - V w) / τ) (𝓝[>] 0) (𝓝 (g d)) := by
  have hline : HasDerivAt (fun τ : ℝ => w + τ • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add w
  have hφ : HasDerivAt (fun τ : ℝ => V (w + τ • d)) (g d) 0 :=
    (by simpa using hV : HasFDerivAt V g (w + (0 : ℝ) • d)).comp_hasDerivAt (0 : ℝ) hline
  refine ((hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi (0 : ℝ)) (by simp)).1
    hφ.hasDerivWithinAt).congr fun τ => ?_
  simp [slope_def_field]

/-- First-order condition for a local minimum on a set, along an admissible segment. -/
lemma kkt {V : Vec n → ℝ} {g : Vec n →L[ℝ] ℝ} {w : Vec n} {s : Set (Vec n)}
    (hmin : IsLocalMinOn V s w) (hV : HasFDerivAt V g w) (d : Vec n) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (hd : ∀ τ ∈ Set.Icc 0 t₀, w + τ • d ∈ s) : 0 ≤ g d := by
  have := hmin.hasFDerivWithinAt_nonneg hV.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset (x := w) (y := w + t₀ • d) ?_)
  · simpa [ht₀] using this
  rw [segment_eq_image']
  rintro _ ⟨θ, hθ, rfl⟩
  simpa [smul_smul] using hd (θ * t₀) ⟨by nlinarith [hθ.1], by nlinarith [hθ.2]⟩

end LocalIndexAux

open Filter Topology in
/-- Lemma 4.3 (solo inequality). -/
theorem Game.soloGrad (G : Game n) (η : ℝ) (hO : G.OneShotFacts) : G.SoloGrad η := by
  refine ⟨fun V hV hDrop w hw i hwi => ?_⟩
  have hD : ∀ u, HasFDerivAt V (fderiv ℝ V u) u := fun u =>
    ((hV.differentiable (by norm_num)) u).hasFDerivAt
  have pos_case : ∀ u ∈ G.Aset η, u i = 0 → (∀ k, k ≠ i → 0 < u k) →
      1 ≤ fderiv ℝ V u (u - G.Rcol i) := by
    intro u hu hui hpos
    obtain ⟨τ₀, hτ₀, hsolo⟩ := hO.solo u i hui hpos
    have hle : fderiv ℝ V u (G.Rcol i - u) ≤ -1 := by
      refine le_of_tendsto (LocalIndexAux.tendsto_slope_line (hD u) (G.Rcol i - u)) ?_
      filter_upwards [Ioo_mem_nhdsGT hτ₀] with τ hτ
      obtain ⟨hE, hh, hY⟩ := hsolo τ hτ.1 hτ.2.le
      have := hDrop u hu.1 _ hE
      rw [hh, hY] at this
      rw [div_le_iff₀ hτ.1]
      linarith
    rw [← neg_sub, map_neg]
    linarith
  -- approximation by points with all other coordinates positive
  let u : ℝ → Vec n := fun ε k => if k = i then 0 else max (w k) ε
  have hcont : Continuous u := continuous_pi fun k => by
    by_cases hk : k = i <;> simp only [u, hk, ite_true, ite_false]
    · exact continuous_const
    · exact continuous_const.max continuous_id
  have hu0 : u 0 = w := funext fun k => by
    by_cases hk : k = i
    · simp [u, hk, hwi]
    · simp [u, hk, max_eq_left (hw.2 k)]
  have hF : Continuous (fun x : Vec n => fderiv ℝ V x (x - G.Rcol i)) :=
    (hV.continuous_fderiv (by norm_num)).clm_apply (continuous_id.sub continuous_const)
  have hT : Tendsto (fun ε => fderiv ℝ V (u ε) (u ε - G.Rcol i)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ V w (w - G.Rcol i))) := by
    have h0 := (hF.comp hcont).tendsto 0
    simp only [Function.comp_def, hu0] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hT ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
  have hB := hO.B_ge_one
  refine pos_case _ ⟨fun k => ?_, fun k => ?_⟩ (by simp [u]) fun k hk => ?_
  · by_cases hk : k = i
    · subst hk; simp only [u, ite_true]; exact ⟨hwi ▸ (hw.1 k).1, by linarith⟩
    · simp only [u, hk, ite_false]
      exact ⟨le_max_of_le_left (hw.1 k).1, max_le (hw.1 k).2 (by linarith [hε.2])⟩
  · by_cases hk : k = i
    · simp only [u, hk, ite_true]; exact le_rfl
    · simp only [u, hk, ite_false]; exact le_max_of_le_left (hw.2 k)
  · simp only [u, hk, ite_false]; exact lt_max_of_lt_right hε.1

open Filter Topology in
/-- Lemma 4.4: no point of `F = D0` is a local minimizer of `V` on `K`. First-order conditions on
the box show that every term of `∑_k ∂_kV(w)(w_k - R_ki)` is `≤ 0`; this contradicts the solo
inequality (Lemma 4.3). -/
theorem Game.noLocalMin (G : Game n) {η : ℝ} (hη : G.Shift η) (hO : G.OneShotFacts) :
    G.NoLocalMin η := by
  classical
  refine ⟨fun V hV hDrop w hw0 hmin => ?_⟩
  obtain ⟨hwA, i, -, hwi⟩ := hw0
  obtain ⟨hwK, hwnn⟩ := id hwA
  have hB := hO.B_ge_one
  have hgD : HasFDerivAt V (fderiv ℝ V w) w := ((hV.differentiable (by norm_num)) w).hasFDerivAt
  set g := fderiv ℝ V w with hg
  let e : Fin n → Vec n := fun k j => if k = j then 1 else 0
  have hdec : ∀ v : Vec n, g v = ∑ k, v k * g (e k) := fun v => g.toLinearMap.pi_apply_eq_sum_univ v
  /- First-order conditions on the box `K = ∏ [λ_k, B]`, `λ_k = μ_k - η`. -/
  have kkt_dir : ∀ (k : Fin n) (σ t : ℝ), 0 < t →
      (∀ τ ∈ Set.Icc 0 t, G.mu k - η ≤ w k + τ * σ ∧ w k + τ * σ ≤ G.B) → 0 ≤ σ * g (e k) :=
    fun k σ t ht h => by
      have := LocalIndexAux.kkt hmin hgD (σ • e k) t ht fun τ hτ l => by
        by_cases hl : l = k
        · subst hl; simpa [e] using h τ hτ
        · simpa [e, Ne.symm hl] using hwK l
      simpa using this
  have kkt_up : ∀ k, w k < G.B → 0 ≤ g (e k) := fun k hk => by
    simpa using kkt_dir k 1 (G.B - w k) (by linarith) fun τ hτ => by
      constructor <;> linarith [(hwK k).1, hτ.1, hτ.2]
  have kkt_down : ∀ k, G.mu k - η < w k → g (e k) ≤ 0 := fun k hk => by
    simpa using kkt_dir k (-1) (w k - (G.mu k - η)) (by linarith) fun τ hτ => by
      constructor <;> linarith [(hwK k).2, hτ.1, hτ.2]
  have hs := (G.soloGrad η hO).solo_grad V hV hDrop w hwA i hwi
  rw [hdec] at hs
  have hterm : ∀ k, (w - G.Rcol i) k * g (e k) ≤ 0 := by
    intro k
    show (w k - G.R k i) * g (e k) ≤ 0
    by_cases hk0 : w k = 0
    · -- `w_k = 0` forces `μ_k ≤ 0`, so `λ_k < 0 < B` and `∂_k V = 0`
      have hμk : G.mu k ≤ 0 := by
        by_contra h
        have h1 := (hwK k).1
        have h2 := hη.lt_mu k (not_le.1 h)
        rw [hk0] at h1
        linarith
      rw [le_antisymm (kkt_down k (by rw [hk0]; linarith [hη.pos]))
        (kkt_up k (by rw [hk0]; linarith)), mul_zero]
    · have hwk : 0 < w k := lt_of_le_of_ne (hwnn k) (Ne.symm hk0)
      have hki : k ≠ i := by rintro rfl; exact hk0 hwi
      have hRb : G.R k i ≤ G.B - 1 := (le_abs_self _).trans (hO.r_bound {i} k)
      have hmub := (hO.mu_bounds k).2
      by_cases hkB : w k = G.B
      · -- `w_k = B`: `∂_k V ≤ 0` and `B - R_ki > 0`
        have h1 := kkt_down k (by rw [hkB]; linarith [hη.pos])
        have h2 : 0 ≤ w k - G.R k i := by linarith
        nlinarith
      · have h1 := kkt_up k (lt_of_le_of_ne (hwK k).2 hkB)
        by_cases hmk : G.mu k - η < w k
        · rw [le_antisymm (kkt_down k hmk) h1, mul_zero]
        · -- `w_k = λ_k > 0`, so `μ_k > 0` and `R_ki ≥ μ_k > λ_k = w_k`
          have hmeq : w k = G.mu k - η := le_antisymm (not_lt.1 hmk) (hwK k).1
          have hμpos : 0 < G.mu k := by linarith [hη.pos]
          have hRk : G.mu k ≤ G.R k i := by
            rcases le_max_iff.1 (hO.mu_le_max k i hki) with h | h
            · exact h
            · linarith
          have : w k - G.R k i ≤ 0 := by linarith [hη.pos]
          nlinarith
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ (univ : Finset (Fin n))) => hterm k)
  rw [Finset.sum_const_zero] at hsum
  linarith

end QG
