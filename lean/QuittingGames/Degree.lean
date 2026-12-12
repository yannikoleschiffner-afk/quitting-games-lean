import QuittingGames.Interfaces

/-!
# Degree of one-shot equilibria (contract `IndexFacts`)
Paper: Section 4.1, Lemma 4.1 (Nash existence `E(w) ≠ ∅` follows from `ind_E`).
-/

noncomputable section

namespace QG

variable {n : ℕ}

namespace DegreeAux

lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

lemma continuous_proj : Continuous (proj : Vec n → Vec n) :=
  continuous_pi fun i => continuous_clamp01.comp (continuous_apply i)

lemma clamp01_add_eq_self_iff {x g : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    clamp01 (x + g) = x ↔ ((0 < x → 0 ≤ g) ∧ (x < 1 → g ≤ 0)) := by
  unfold clamp01
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> intro h <;> grind

lemma clamp01_of_nonpos {x : ℝ} (h : x ≤ 0) : clamp01 x = 0 := max_eq_left (min_le_of_right_le h)

lemma proj_of_mixed {p : Vec n} (hp : IsMixed p) : proj p = p :=
  funext fun i => by simp only [proj, clamp01, min_eq_right (hp i).2, max_eq_right (hp i).1]

lemma mixed_Phi (G : Game n) (w z : Vec n) : IsMixed (G.Phi w z) := fun _ =>
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma mem_Omega0 {z : Vec n} : z ∈ Omega0 n ↔ ∀ i, -1 < z i ∧ z i < 2 := by simp [Omega0]

lemma isOpen_Omega0 : IsOpen (Omega0 n) :=
  isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)

lemma isBounded_of_subset_Omega0 {O : Set (Vec n)} (h : O ⊆ Omega0 n) : Bornology.IsBounded O :=
  (Metric.isBounded_Icc (fun _ => (-1 : ℝ)) (fun _ => 2)).subset
    (h.trans fun _ hz => ⟨fun i => (mem_Omega0.1 hz i).1.le, fun i => (mem_Omega0.1 hz i).2.le⟩)

lemma mixed_mem_Omega0 {p : Vec n} (hp : IsMixed p) : p ∈ Omega0 n :=
  mem_Omega0.2 fun i => ⟨by linarith [(hp i).1], by linarith [(hp i).2]⟩

section

variable (G : Game n) (hO : G.OneShotFacts)
include hO

lemma continuous_Phi : Continuous (fun q : Vec n × Vec n => G.Phi q.1 q.2) := by
  have h1 : Continuous (fun q : Vec n × Vec n => (q.1, proj q.2)) :=
    continuous_fst.prodMk (continuous_proj.comp continuous_snd)
  have hg : Continuous (fun q : Vec n × Vec n => fun i => G.gain q.1 (proj q.2) i) :=
    continuous_pi fun i => ((hO.gain_continuous i).comp h1).congr (fun _ => rfl)
  exact (continuous_proj.comp ((continuous_proj.comp continuous_snd).add hg)).congr (fun _ => rfl)

lemma continuous_fmap2 : Continuous (fun q : Vec n × Vec n => G.fmap q.1 q.2) :=
  (continuous_snd.sub (continuous_Phi G hO)).congr (fun _ => rfl)

lemma continuous_Phi1 (w : Vec n) : Continuous (G.Phi w) :=
  ((continuous_Phi G hO).comp (continuous_const.prodMk continuous_id)).congr (fun _ => rfl)

omit hO in
lemma fmap_eq_zero_iff (w z : Vec n) : G.fmap w z = 0 ↔ z ∈ G.E w := by
  unfold Game.fmap
  rw [sub_eq_zero]
  constructor
  · intro h
    have hm : IsMixed z := by rw [h]; exact mixed_Phi G w z
    have hpz := proj_of_mixed hm
    refine ⟨hm, fun i => (clamp01_add_eq_self_iff (hm i).1 (hm i).2).1 ?_⟩
    simpa [Game.Phi, proj, hpz] using (congrFun h i).symm
  · rintro ⟨hm, hg⟩
    have hpz := proj_of_mixed hm
    funext i
    simpa [Game.Phi, proj, hpz] using ((clamp01_add_eq_self_iff (hm i).1 (hm i).2).2 (hg i)).symm

omit hO in
lemma E_subset_Omega0 (w : Vec n) : G.E w ⊆ Omega0 n := fun _ hp => mixed_mem_Omega0 hp.1

lemma isClosed_E (w : Vec n) : IsClosed (G.E w) := by
  have : G.E w = G.fmap w ⁻¹' {0} := by ext z; simp [fmap_eq_zero_iff]
  rw [this]
  exact isClosed_singleton.preimage ((continuous_fmap2 G hO).comp
    (continuous_const.prodMk continuous_id))

lemma isCompact_E (w : Vec n) : IsCompact (G.E w) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_E G hO w)
    ((Metric.isBounded_Icc (0 : Vec n) 1).subset
      (fun _ hp => ⟨fun i => (hp.1 i).1, fun i => (hp.1 i).2⟩))

omit hO in
lemma deg_empty (D : DegreeTheory n) (f : Vec n → Vec n) : D.deg f ∅ = 0 := by
  have := D.additivity f ∅ ∅ ∅ isOpen_empty Bornology.isBounded_empty (by simp)
    isOpen_empty isOpen_empty le_rfl le_rfl (Set.disjoint_empty _) (by simp)
  linarith

lemma deg_add (D : DegreeTheory n) (w : Vec n) {O O₁ O₂ : Set (Vec n)} (hOo : IsOpen O)
    (hOs : O ⊆ Omega0 n) (h1 : IsOpen O₁) (h2 : IsOpen O₂) (s1 : O₁ ⊆ O) (s2 : O₂ ⊆ O)
    (hd : Disjoint O₁ O₂) (hz : ∀ z ∈ closure O, z ∈ G.E w → z ∈ O₁ ∪ O₂) :
    D.deg (G.fmap w) O = D.deg (G.fmap w) O₁ + D.deg (G.fmap w) O₂ :=
  D.additivity _ O O₁ O₂ hOo (isBounded_of_subset_Omega0 hOs)
    ((continuous_fmap2 G hO).comp (continuous_const.prodMk continuous_id)).continuousOn
    h1 h2 s1 s2 hd (fun z hz' hf0 => hz'.2 (hz z hz'.1 ((fmap_eq_zero_iff G w z).1 hf0)))

lemma deg_excise (D : DegreeTheory n) (w : Vec n) {O O₁ : Set (Vec n)} (hOo : IsOpen O)
    (hOs : O ⊆ Omega0 n) (h1 : IsOpen O₁) (s1 : O₁ ⊆ O)
    (hz : ∀ z ∈ closure O, z ∈ G.E w → z ∈ O₁) :
    D.deg (G.fmap w) O = D.deg (G.fmap w) O₁ := by
  rw [deg_add G hO D w hOo hOs h1 isOpen_empty s1 (Set.empty_subset _) (Set.disjoint_empty _)
    (fun z hz' hzE => Or.inl (hz z hz' hzE)), deg_empty, add_zero]

lemma ind_eq_of_isolates (D : DegreeTheory n) (w : Vec n) {S O : Set (Vec n)}
    (h : G.Isolates w S O) : G.ind D w S = D.deg (G.fmap w) O := by
  have hex : ∃ O, G.Isolates w S O := ⟨O, h⟩
  unfold Game.ind
  simp only [hex, ↓reduceDIte]
  obtain ⟨ho, hs, hSO, hc⟩ := hex.choose_spec
  obtain ⟨ho', hs', hSO', hc'⟩ := h
  have hint : ∀ {A : Set (Vec n)}, closure A ∩ G.E w = S → ∀ {B}, S ⊆ B →
      ∀ z ∈ closure A, z ∈ G.E w → z ∈ B := fun hA _ hB z hz hzE => hB (by rw [← hA]; exact ⟨hz, hzE⟩)
  rw [deg_excise G hO D w ho hs (ho.inter ho') Set.inter_subset_left
      (hint hc (Set.subset_inter hSO hSO')),
    deg_excise G hO D w ho' hs' (ho.inter ho') Set.inter_subset_right
      (hint hc' (Set.subset_inter hSO hSO'))]

omit hO in
lemma isolates_mono {w : Vec n} {S O O' : Set (Vec n)} (h : G.Isolates w S O) (ho' : IsOpen O')
    (hsub : O' ⊆ O) (hS : S ⊆ O') : G.Isolates w S O' := by
  obtain ⟨ho, hs, hSO, hc⟩ := h
  refine ⟨ho', hsub.trans hs, hS, Set.Subset.antisymm ?_ fun z hz => ⟨subset_closure (hS hz), ?_⟩⟩
  · rw [← hc]; exact Set.inter_subset_inter_left _ (closure_mono hsub)
  · have : z ∈ closure O ∩ G.E w := hc.symm ▸ hz
    exact this.2

lemma exists_isolates (w : Vec n) (S : Set (Vec n)) (hS : G.IsolatedIn w S) :
    ∃ O, G.Isolates w S O := by
  obtain ⟨hSE, hSc, hDc⟩ := hS
  obtain ⟨δ, hδ, hsub⟩ := ((isCompact_E G hO w).of_isClosed_subset hSc hSE).exists_cthickening_subset_open
    hDc.isOpen_compl (fun z hz hz' => hz'.2 hz)
  refine ⟨Metric.thickening δ S ∩ Omega0 n, Metric.isOpen_thickening.inter isOpen_Omega0,
    Set.inter_subset_right,
    Set.subset_inter (Metric.self_subset_thickening hδ S) (hSE.trans (E_subset_Omega0 G w)),
    Set.Subset.antisymm ?_ fun z hz => ⟨subset_closure ⟨Metric.self_subset_thickening hδ S hz,
      E_subset_Omega0 G w (hSE hz)⟩, hSE hz⟩⟩
  rintro z ⟨hz, hzE⟩
  by_contra hzS
  exact hsub (Metric.closure_thickening_subset_cthickening δ S
    (closure_mono Set.inter_subset_left hz)) ⟨hzE, hzS⟩

/-- Degree of `f_w` is `1` on any `O` where the homotopy `z - (tΦ_w z + (1-t)c)` has no zero
on the frontier. -/
lemma deg_fmap_eq_one (D : DegreeTheory n) (w c : Vec n) {O : Set (Vec n)} (ho : IsOpen O)
    (hb : Bornology.IsBounded O) (hc : c ∈ O)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ frontier O, z - (t • G.Phi w z + (1 - t) • c) ≠ 0) :
    D.deg (G.fmap w) O = 1 := by
  have hP := continuous_Phi1 G hO w
  have hh := D.homotopy (fun t z => z - (t • G.Phi w z + (1 - t) • c)) O ho hb
    (by fun_prop : Continuous fun q : ℝ × Vec n => q.2 - (q.1 • G.Phi w q.2 + (1 - q.1) • c)).continuousOn h
  have e0 : (fun z : Vec n => z - ((0 : ℝ) • G.Phi w z + (1 - (0 : ℝ)) • c)) = fun z => z - c := by
    funext z; simp
  have e1 : (fun z : Vec n => z - ((1 : ℝ) • G.Phi w z + (1 - (1 : ℝ)) • c)) = G.fmap w := by
    funext z; simp [Game.fmap]
  rw [e0, e1] at hh
  rw [← hh]
  exact D.normalization _ c ho hb hc

lemma deg_Omega0 (D : DegreeTheory n) (w : Vec n) : D.deg (G.fmap w) (Omega0 n) = 1 := by
  refine deg_fmap_eq_one G hO D w (fun _ => 1 / 2) isOpen_Omega0
    (isBounded_of_subset_Omega0 subset_rfl)
    (mem_Omega0.2 fun _ => ⟨by norm_num, by norm_num⟩) fun t ht z hz h0 => ?_
  rw [sub_eq_zero] at h0
  refine (Set.eq_empty_iff_forall_notMem.1 isOpen_Omega0.inter_frontier_eq) z ⟨?_, hz⟩
  refine mixed_mem_Omega0 fun i => ?_
  have hi := congrFun h0 i
  have := mixed_Phi G w z i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
  obtain ⟨ht0, ht1⟩ := ht
  constructor <;> nlinarith

lemma gain_zero (w : Vec n) (i : Fin n) : G.gain w 0 i = -w i := by
  have h0 : ∀ T : Finset (Fin n), (0 : ℝ) ^ T.card = if T = ∅ then 1 else 0 := fun T => by
    simp [zero_pow_eq, Finset.card_eq_zero]
  simp [Game.gain, Game.contPay, Game.quitPay, Game.contTerm, rivalQ, rivalProb, h0, hO.norm i]

lemma ind_zero_of_pos (D : DegreeTheory n) (w : Vec n) (hw : ∀ i, 0 < w i) :
    G.IsolatedIn w {0} ∧ G.ind D w {0} = 1 := by
  have hev : ∀ᶠ z in nhds (0 : Vec n), ∀ i, proj z i + G.gain w (proj z) i < 0 := by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous (fun z : Vec n => proj z i + G.gain w (proj z) i) :=
      ((continuous_apply i).comp continuous_proj).add
        (((hO.gain_continuous i).comp (continuous_const.prodMk continuous_proj)).congr
          (fun _ => rfl))
    refine hc.continuousAt.eventually_lt continuousAt_const ?_
    rw [proj_of_mixed (fun _ => by simp : IsMixed (0 : Vec n)), gain_zero G hO w i]
    simp [hw i]
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 hev
  have hPhi : ∀ z : Vec n, dist z 0 < ε → G.Phi w z = 0 := fun z hz => funext fun i =>
    clamp01_of_nonpos (hεP hz i).le
  have hEz : ∀ z : Vec n, dist z 0 < ε → z ∈ G.E w → z = 0 := fun z hz hzE => by
    have h := (fmap_eq_zero_iff G w z).2 hzE
    rwa [Game.fmap, hPhi z hz, sub_zero] at h
  have h0E : (0 : Vec n) ∈ G.E w := (hO.zero_mem_E w).2 fun i => (hw i).le
  have hIso : G.IsolatedIn w {0} := by
    refine ⟨Set.singleton_subset_iff.2 h0E, isClosed_singleton, ?_⟩
    have : G.E w \ {0} = G.E w ∩ (Metric.ball (0 : Vec n) ε)ᶜ := by
      ext z
      refine ⟨fun ⟨hz, h0⟩ => ⟨hz, fun h => h0 (hEz z h hz)⟩, fun ⟨hz, h⟩ => ⟨hz, fun h0 => h ?_⟩⟩
      rw [Set.mem_singleton_iff.1 h0]; exact Metric.mem_ball_self hε
    rw [this]
    exact (isClosed_E G hO w).inter Metric.isOpen_ball.isClosed_compl
  refine ⟨hIso, ?_⟩
  obtain ⟨δ, hδ, hδε, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ δ < 1 :=
    ⟨min ε 1 / 2, half_pos (lt_min hε one_pos), by linarith [min_le_left ε 1],
      by linarith [min_le_right ε 1]⟩
  have hcl : ∀ z ∈ closure (Metric.ball (0 : Vec n) δ), dist z 0 < ε := fun z hz =>
    (Metric.mem_closedBall.1 (Metric.closure_ball_subset_closedBall hz)).trans_lt hδε
  have hballO : Metric.ball (0 : Vec n) δ ⊆ Omega0 n := fun z hz =>
    mem_Omega0.2 fun i => by
      have := abs_lt.1 ((Real.norm_eq_abs _ ▸ norm_le_pi_norm z i).trans_lt
        ((dist_zero_right z ▸ Metric.mem_ball.1 hz).trans hδ1))
      constructor <;> linarith [this.1, this.2]
  have h0ball : (0 : Vec n) ∈ Metric.ball (0 : Vec n) δ := Metric.mem_ball_self hδ
  have hIs : G.Isolates w {0} (Metric.ball 0 δ) :=
    ⟨Metric.isOpen_ball, hballO, Set.singleton_subset_iff.2 h0ball,
      Set.Subset.antisymm (fun z ⟨hz, hzE⟩ => hEz z (hcl z hz) hzE)
        (by rintro z rfl; exact ⟨subset_closure h0ball, h0E⟩)⟩
  rw [ind_eq_of_isolates G hO D w hIs]
  refine deg_fmap_eq_one G hO D w 0 Metric.isOpen_ball Metric.isBounded_ball h0ball
    fun t _ z hz h0 => ?_
  simp only [hPhi z (hcl z (frontier_subset_closure hz)), smul_zero, add_zero, sub_zero] at h0
  subst h0
  exact (Set.eq_empty_iff_forall_notMem.1 Metric.isOpen_ball.inter_frontier_eq) 0 ⟨h0ball, hz⟩

lemma ind_union (D : DegreeTheory n) (w : Vec n) (S₁ S₂ : Set (Vec n)) (h₁ : G.IsolatedIn w S₁)
    (h₂ : G.IsolatedIn w S₂) (hd : Disjoint S₁ S₂) :
    G.ind D w (S₁ ∪ S₂) = G.ind D w S₁ + G.ind D w S₂ := by
  have h12 : G.IsolatedIn w (S₁ ∪ S₂) := by
    refine ⟨Set.union_subset h₁.1 h₂.1, h₁.2.1.union h₂.2.1, ?_⟩
    have : G.E w \ (S₁ ∪ S₂) = (G.E w \ S₁) ∩ (G.E w \ S₂) := by
      ext z; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]; tauto
    rw [this]
    exact h₁.2.2.inter h₂.2.2
  obtain ⟨O, hO12⟩ := exists_isolates G hO w _ h12
  obtain ⟨O₁, hO₁⟩ := exists_isolates G hO w _ h₁
  obtain ⟨O₂, hO₂⟩ := exists_isolates G hO w _ h₂
  have avoid : ∀ {A B OB : Set (Vec n)}, A ⊆ G.E w → Disjoint A B →
      G.Isolates w B OB → A ⊆ (closure OB)ᶜ := by
    intro A B OB hA hAB hB z hz hzc
    have : z ∈ closure OB ∩ G.E w := ⟨hzc, hA hz⟩
    rw [hB.2.2.2] at this
    exact Set.disjoint_left.1 hAB hz this
  have hU₁o : IsOpen (O₁ ∩ O ∩ (closure O₂)ᶜ) :=
    (hO₁.1.inter hO12.1).inter isClosed_closure.isOpen_compl
  have hU₂o : IsOpen (O₂ ∩ O ∩ (closure O₁)ᶜ) :=
    (hO₂.1.inter hO12.1).inter isClosed_closure.isOpen_compl
  have hS₁ : S₁ ⊆ O₁ ∩ O ∩ (closure O₂)ᶜ := Set.subset_inter (Set.subset_inter hO₁.2.2.1
    (Set.subset_union_left.trans hO12.2.2.1)) (avoid h₁.1 hd hO₂)
  have hS₂ : S₂ ⊆ O₂ ∩ O ∩ (closure O₁)ᶜ := Set.subset_inter (Set.subset_inter hO₂.2.2.1
    (Set.subset_union_right.trans hO12.2.2.1)) (avoid h₂.1 hd.symm hO₁)
  rw [ind_eq_of_isolates G hO D w hO12,
    ind_eq_of_isolates G hO D w (isolates_mono G hO₁ hU₁o (fun _ hz => hz.1.1) hS₁),
    ind_eq_of_isolates G hO D w (isolates_mono G hO₂ hU₂o (fun _ hz => hz.1.1) hS₂)]
  refine deg_add G hO D w hO12.1 hO12.2.1 hU₁o hU₂o (fun _ hz => hz.1.2) (fun _ hz => hz.1.2)
    (Set.disjoint_left.2 fun z hz1 hz2 => hz1.2 (subset_closure hz2.1.1)) fun z hz hzE => ?_
  have : z ∈ closure O ∩ G.E w := ⟨hz, hzE⟩
  rw [hO12.2.2.2] at this
  exact this.imp (fun h => hS₁ h) (fun h => hS₂ h)

lemma deg_locally_const (D : DegreeTheory n) (w₀ : Vec n) (O : Set (Vec n)) (hOo : IsOpen O)
    (hOs : O ⊆ Omega0 n) (hfr : ∀ p ∈ frontier O, p ∉ G.E w₀) :
    ∀ᶠ w in nhds w₀, (∀ p ∈ frontier O, p ∉ G.E w) ∧
      D.deg (G.fmap w) O = D.deg (G.fmap w₀) O := by
  have hbdd := isBounded_of_subset_Omega0 hOs
  have hFc : IsCompact (frontier O) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hbdd.closure.subset frontier_subset_closure)
  have hc2 := continuous_fmap2 G hO
  have key : ∀ᶠ w in nhds w₀, ∀ z ∈ frontier O, G.fmap w z ≠ 0 :=
    hFc.eventually_forall_of_forall_eventually (P := fun w z => G.fmap w z ≠ 0) fun z hz =>
      hc2.continuousAt.eventually_ne fun h => hfr z hz ((fmap_eq_zero_iff G w₀ z).1 h)
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 key
  rw [Metric.eventually_nhds_iff]
  refine ⟨ε, hε, fun w hw => ⟨fun p hp hpE => hεP hw p hp ((fmap_eq_zero_iff G w p).2 hpE), ?_⟩⟩
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (w₀ + t • (w - w₀)) w₀ < ε := fun t ht => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1,
      ← dist_eq_norm]
    calc t * dist w w₀ ≤ 1 * dist w w₀ := by gcongr; exact ht.2
      _ < ε := by rw [one_mul]; exact hw
  have hh := D.homotopy (fun t z => G.fmap (w₀ + t • (w - w₀)) z) O hOo hbdd
    (hc2.comp (by fun_prop : Continuous fun q : ℝ × Vec n => (w₀ + q.1 • (w - w₀), q.2))).continuousOn
    (fun t ht z hz => hεP (hseg t ht) z hz)
  simpa only [zero_smul, add_zero, one_smul, add_sub_cancel] using hh.symm

end
end DegreeAux

open DegreeAux in
theorem Game.indexFacts (G : Game n) (D : DegreeTheory n) (hO : G.OneShotFacts) :
    G.IndexFacts D := by
  have hempty : ∀ w, G.ind D w ∅ = 0 := fun w => by
    rw [ind_eq_of_isolates G hO D w (O := ∅) ⟨isOpen_empty, Set.empty_subset _, subset_rfl, by simp⟩,
      deg_empty]
  have hE : ∀ w, G.ind D w (G.E w) = 1 := fun w => by
    rw [ind_eq_of_isolates G hO D w
      ⟨isOpen_Omega0, subset_rfl, E_subset_Omega0 G w,
        Set.inter_eq_right.2 ((E_subset_Omega0 G w).trans subset_closure)⟩,
      deg_Omega0 G hO D w]
  refine
    { E_nonempty := fun w => ?_
      exists_isolates := exists_isolates G hO
      ind_eq := fun w S O h => ind_eq_of_isolates G hO D w h
      ind_E := hE
      ind_empty := hempty
      ind_union := ind_union G hO D
      ind_zero_of_pos := ind_zero_of_pos G hO D
      deg_locally_const := deg_locally_const G hO D }
  by_contra h
  have h1 := hE w
  rw [Set.not_nonempty_iff_eq_empty.1 h, hempty w] at h1
  norm_num at h1

end QG
