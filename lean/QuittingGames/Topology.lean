import QuittingGames.Interfaces

/-!
# Sublevel components, first bad sublevel, and the contradiction
Paper: Section 4.3 (Lemma 4.5) and Section 5 (Lemmas 5.2, 5.3, Proposition 5.4). Components of
`U_a = {w ∈ K | V w < a}` are path components; local constancy of the selected index is derived
from one compactness lemma (`TopologyAux.key`).
-/

open Finset

noncomputable section

namespace QG

variable {n : ℕ}

namespace TopologyAux

open Set Filter Topology Metric

variable {G : Game n} {D : DegreeTheory n} {V : Vec n → ℝ} {η : ℝ}

lemma K_eq (G : Game n) (η : ℝ) : G.K η = Set.univ.pi (fun i => Icc (G.mu i - η) G.B) := by
  ext w; simp only [Game.K, mem_univ_pi, Set.mem_Icc]; rfl

lemma K_compact (G : Game n) (η : ℝ) : IsCompact (G.K η) := by
  rw [K_eq]; exact isCompact_univ_pi (fun _ => isCompact_Icc)

lemma K_convex (G : Game n) (η : ℝ) : Convex ℝ (G.K η) := by
  rw [K_eq]; exact convex_pi (fun i _ => convex_Icc _ _)

lemma eq_zero_of_hazard (hO : G.OneShotFacts) {w p : Vec n} (hp : p ∈ G.E w)
    (h : hazard p ≤ 0) : p = 0 := by
  by_contra hne
  linarith [hO.hazard_pos p (hO.E_mixed w p hp) hne]

lemma hazard_nonneg (hO : G.OneShotFacts) {w p : Vec n} (hp : p ∈ G.E w) : 0 ≤ hazard p :=
  (hO.hazard_mem p (hO.E_mixed w p hp)).1

lemma haz_lb (hO : G.OneShotFacts) {m : ℝ} (hm : 0 < m) :
    ∃ h > 0, ∀ w : Vec n, (∀ i, m ≤ w i) → ∀ p ∈ G.E w, p ≠ 0 → h ≤ hazard p :=
  have : 0 < G.B := by linarith [hO.B_ge_one]
  ⟨_, lt_min (by norm_num) (by positivity), hO.hazard_lb m hm⟩

/-- Sublevel set `U_a = {w ∈ K | V w < a}`. -/
def U (G : Game n) (η : ℝ) (V : Vec n → ℝ) (a : ℝ) : Set (Vec n) := {w | w ∈ G.K η ∧ V w < a}

lemma U_mono {a b : ℝ} (h : a ≤ b) : U G η V a ⊆ U G η V b :=
  fun _ hw => ⟨hw.1, hw.2.trans_le h⟩

lemma out_le (hdrop : G.Drop η V) {w p : Vec n} (hw : w ∈ G.K η)
    (hp : p ∈ G.E w) : V (G.Y w p) + hazard p ≤ V w := by
  have := hdrop w hw p hp; linarith

/-- The box is invariant (Lemma 3.2). -/
lemma box (hO : G.OneShotFacts) (hS : G.Shift η) {w p : Vec n} (hw : w ∈ G.K η) (hp : p ∈ G.E w) :
    G.Y w p ∈ G.K η :=
  hO.box_inv η hS.pos.le w hw p hp

lemma out_mem_U (hO : G.OneShotFacts) (hS : G.Shift η) (hdrop : G.Drop η V) {a : ℝ} {w p : Vec n}
    (hw : w ∈ U G η V a) (hp : p ∈ G.E w) : G.Y w p ∈ U G η V a :=
  ⟨box hO hS hw.1 hp, by linarith [out_le hdrop hw.1 hp, hazard_nonneg hO hp, hw.2]⟩

lemma mem_pc {F : Set (Vec n)} {x y : Vec n} : y ∈ pathComponentIn F x ↔ JoinedIn F x y :=
  Iff.rfl

lemma extend_mem {x y : Vec n} {F : Set (Vec n)} (γ : Path x y) (h : ∀ t, γ t ∈ F) (t : ℝ) :
    γ.extend t ∈ F := h _

lemma joined_seg {γ : ℝ → Vec n} {F : Set (Vec n)} {x y : Vec n} {a b : ℝ} (h0 : γ a = x)
    (h1 : γ b = y) (hab : a ≤ b) (hc : ContinuousOn γ (Icc a b)) (hF : ∀ t ∈ Icc a b, γ t ∈ F) :
    JoinedIn F x y := by
  subst h0 h1
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, a + s * (b - a) ∈ Icc a b := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  refine JoinedIn.ofLine (f := fun s => γ (a + s * (b - a))) (hc.comp (by fun_prop) hm)
    (by simp) (by simp) ?_
  rintro _ ⟨s, hs, rfl⟩
  exact hF _ (hm s hs)

lemma local_join (hVc : Continuous V) {a : ℝ} {w : Vec n} (hw : w ∈ U G η V a) :
    ∃ ε > 0, ∀ y ∈ G.K η, dist y w < ε → JoinedIn (U G η V a) w y := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((hVc.tendsto w).eventually (eventually_lt_nhds hw.2))
  refine ⟨ε, hε, fun y hy hyd => JoinedIn.of_segment_subset fun z hz => ⟨?_, hball ?_⟩⟩
  · exact (K_convex G η).segment_subset hw.1 hy hz
  · exact (convex_ball w ε).segment_subset (mem_ball_self hε) (mem_ball.2 hyd) hz

lemma comp_relopen (hVc : Continuous V) {a : ℝ} {x w : Vec n}
    (hw : w ∈ pathComponentIn (U G η V a) x) :
    ∃ ε > 0, ∀ y ∈ G.K η, dist y w < ε → y ∈ pathComponentIn (U G η V a) x := by
  have hw' : JoinedIn (U G η V a) x w := hw
  obtain ⟨ε, hε, h⟩ := local_join hVc hw'.mem.2
  exact ⟨ε, hε, fun y hy hd => hw'.trans (h y hy hd)⟩

lemma relopen_sub {S : Set (Vec n)} (hS : ∀ w ∈ S, ∃ ε > 0, ∀ y ∈ G.K η, dist y w < ε → y ∈ S) :
    S ⊆ interior (S ∪ (G.K η)ᶜ) := fun w hw => by
  obtain ⟨ε, hε, h⟩ := hS w hw
  refine mem_interior.2 ⟨ball w ε, fun y hy => ?_, isOpen_ball, mem_ball_self hε⟩
  by_cases hyK : y ∈ G.K η
  · exact Or.inl (h y hyK (mem_ball.1 hy))
  · exact Or.inr hyK

lemma trace {S : Set (Vec n)} {y : Vec n} (hy : y ∈ G.K η) (h : y ∈ interior (S ∪ (G.K η)ᶜ)) : y ∈ S :=
  (interior_subset h).resolve_right (not_not.2 hy)

lemma comp_opens (hVc : Continuous V) (a : ℝ) (x : Vec n) :
    ∃ O₁ O₂ : Set (Vec n), IsOpen O₁ ∧ IsOpen O₂ ∧
      pathComponentIn (U G η V a) x ⊆ O₁ ∧
      (∀ y ∈ G.K η, y ∈ O₁ → y ∈ pathComponentIn (U G η V a) x) ∧
      (∀ y ∈ U G η V a, y ∉ pathComponentIn (U G η V a) x → y ∈ O₂) ∧
      (∀ y ∈ G.K η, y ∈ O₂ → y ∉ pathComponentIn (U G η V a) x) :=
  ⟨_, _, isOpen_interior, isOpen_interior,
    relopen_sub fun _ hw => comp_relopen hVc hw, fun _ hy => trace hy,
    fun _ hy hyC => relopen_sub (S := {y | y ∈ U G η V a ∧ y ∉ pathComponentIn (U G η V a) x})
      (fun _ ⟨hw, hnC⟩ => by
        obtain ⟨ε, hε, h⟩ := local_join hVc hw
        exact ⟨ε, hε, fun y hy hd => ⟨(h y hy hd).mem.2, fun hyC => hnC (hyC.trans (h y hy hd).symm)⟩⟩)
      ⟨hy, hyC⟩,
    fun _ hy hO => (trace (S := {y | y ∈ U G η V a ∧ y ∉ pathComponentIn (U G η V a) x}) hy hO).2⟩

lemma usc (hO : G.OneShotFacts) {w₀ : Vec n} {N : Set (Vec n × Vec n)} (hN : IsOpen N)
    (h0 : ∀ p ∈ G.E w₀, (w₀, p) ∈ N) : ∀ᶠ w in 𝓝 w₀, ∀ p ∈ G.E w, (w, p) ∈ N := by
  set F := (closedBall w₀ 1 ×ˢ Set.univ.pi fun _ => Icc (0 : ℝ) 1) ∩
    ({q : Vec n × Vec n | q.2 ∈ G.E q.1} ∩ Nᶜ)
  have hF : IsCompact F :=
    ((isCompact_closedBall w₀ 1).prod (isCompact_univ_pi fun _ => isCompact_Icc)).inter_right
      (hO.E_graph_closed.inter hN.isClosed_compl)
  have hw₀ : w₀ ∉ Prod.fst '' F := by
    rintro ⟨⟨w, p⟩, ⟨-, hpE, hpN⟩, rfl⟩
    exact hpN (h0 p hpE)
  filter_upwards [(hF.image continuous_fst).isClosed.isOpen_compl.mem_nhds hw₀,
    closedBall_mem_nhds w₀ one_pos] with w hw hwb p hp
  by_contra hc
  exact hw ⟨(w, p), ⟨⟨hwb, fun i _ => hO.E_mixed w p hp i⟩, hp, hc⟩, rfl⟩

/-- Key lemma (the compactness argument of Lemmas 4.5 and 5.3). -/
lemma key (hO : G.OneShotFacts) (hI : G.IndexFacts D) {w₀ : Vec n}
    {S : Vec n → Set (Vec n)} {Wd : Set (Vec n)} {A₁ A₂ : Set (Vec n × Vec n)}
    (h1 : IsOpen A₁) (h2 : IsOpen A₂) (hSE : ∀ w ∈ Wd, S w ⊆ G.E w)
    (hA : ∀ w ∈ Wd, ∀ p ∈ G.E w, ((w, p) ∈ A₁ → p ∈ S w) ∧ ((w, p) ∈ A₂ → p ∉ S w))
    (hw₀ : w₀ ∈ Wd) (hcov : ∀ p ∈ G.E w₀, (w₀, p) ∈ A₁ ∨ (w₀, p) ∈ A₂) :
    G.IsolatedIn w₀ (S w₀) ∧
      ∀ᶠ w in 𝓝 w₀, w ∈ Wd → G.ind D w (S w) = G.ind D w₀ (S w₀) := by
  have hcont : Continuous (fun p : Vec n => (w₀, p)) := by fun_prop
  have hEc : IsClosed (G.E w₀) :=
    hO.E_graph_closed.preimage (f := fun p => (w₀, p)) hcont
  have hiso : G.IsolatedIn w₀ (S w₀) := by
    refine ⟨hSE w₀ hw₀, ?_, ?_⟩
    · convert hEc.inter (h2.isClosed_compl.preimage hcont) using 1
      ext p
      exact ⟨fun hp => ⟨hSE w₀ hw₀ hp, fun h => (hA w₀ hw₀ p (hSE _ hw₀ hp)).2 h hp⟩,
        fun ⟨hpE, hpA⟩ => (hA w₀ hw₀ p hpE).1 ((hcov p hpE).resolve_right hpA)⟩
    · convert hEc.inter (h1.isClosed_compl.preimage hcont) using 1
      ext p
      exact ⟨fun ⟨hpE, hpS⟩ => ⟨hpE, fun h => hpS ((hA w₀ hw₀ p hpE).1 h)⟩,
        fun ⟨hpE, hpA⟩ => ⟨hpE, fun hpS => (hcov p hpE).elim hpA
          fun h => (hA w₀ hw₀ p hpE).2 h hpS⟩⟩
  refine ⟨hiso, ?_⟩
  obtain ⟨O, hOo, hOΩ, hSO, hclO⟩ := hI.exists_isolates w₀ (S w₀) hiso
  have hfr : ∀ p ∈ frontier O, p ∉ G.E w₀ := fun p hp hpE =>
    (hOo.frontier_eq ▸ hp).2 (hSO (by rw [← hclO]; exact ⟨(hOo.frontier_eq ▸ hp).1, hpE⟩))
  set N : Set (Vec n × Vec n) :=
    (A₁ ∩ {q | q.2 ∈ O}) ∪ (A₂ ∩ {q | q.2 ∈ (closure O)ᶜ})
  have hNo : IsOpen N :=
    (h1.inter (hOo.preimage continuous_snd)).union
      (h2.inter (isClosed_closure.isOpen_compl.preimage continuous_snd))
  have hN0 : ∀ p ∈ G.E w₀, (w₀, p) ∈ N := by
    intro p hpE
    by_cases hp : p ∈ S w₀
    · exact Or.inl ⟨(hcov p hpE).resolve_right fun h => (hA w₀ hw₀ p hpE).2 h hp, hSO hp⟩
    · refine Or.inr ⟨(hcov p hpE).resolve_left fun h => hp ((hA w₀ hw₀ p hpE).1 h),
        fun hc => hp ?_⟩
      rw [← hclO]; exact ⟨hc, hpE⟩
  filter_upwards [usc hO hNo hN0, hI.deg_locally_const w₀ O hOo hOΩ hfr] with w hw hdw hwW
  have hSw : S w ⊆ O := fun p hp => (hw p (hSE w hwW hp)).elim (·.2) fun h =>
    absurd hp ((hA w hwW p (hSE w hwW hp)).2 h.1)
  have hIw : G.Isolates w (S w) O := by
    refine ⟨hOo, hOΩ, hSw, Set.Subset.antisymm ?_ fun p hp =>
      ⟨subset_closure (hSw hp), hSE w hwW hp⟩⟩
    rintro p ⟨hc, hE⟩
    exact (hw p hE).elim (fun h => (hA w hwW p hE).1 h.1) fun h => absurd hc h.2
  rw [hI.ind_eq w (S w) O hIw, hI.ind_eq w₀ (S w₀) O ⟨hOo, hOΩ, hSO, hclO⟩, hdw.2]

lemma const_on (f : Vec n → ℝ) {Wd S : Set (Vec n)}
    (hloc : ∀ w₀ ∈ Wd, ∀ᶠ w in 𝓝 w₀, w ∈ Wd → f w = f w₀) (hS : IsPreconnected S)
    (hSW : S ⊆ Wd) {x y : Vec n} (hx : x ∈ S) (hy : y ∈ S) : f x = f y :=
  eq_of_locallyConst hS (fun z hz => eventually_nhdsWithin_iff.2 <| by
    filter_upwards [hloc z (hSW hz)] with w hw hwS using hw (hSW hwS)) hx hy

/-- `S_C(w) = {p ∈ E(w) | Y(w,p) ∈ C}`. -/
def Sel (G : Game n) (C : Set (Vec n)) (w : Vec n) : Set (Vec n) :=
  {p | p ∈ G.E w ∧ G.Y w p ∈ C}

lemma sel_key (hO : G.OneShotFacts) (hS : G.Shift η) (hI : G.IndexFacts D) (hVc : Continuous V)
    (hdrop : G.Drop η V) {a : ℝ} (x : Vec n) {w₀ : Vec n} (hw₀ : w₀ ∈ U G η V a) :
    G.IsolatedIn w₀ (Sel G (pathComponentIn (U G η V a) x) w₀) ∧
      ∀ᶠ w in 𝓝 w₀, w ∈ U G η V a → G.ind D w (Sel G (pathComponentIn (U G η V a) x) w) =
        G.ind D w₀ (Sel G (pathComponentIn (U G η V a) x) w₀) := by
  obtain ⟨O₁, O₂, h1o, h2o, h1s, h1t, h2s, h2t⟩ := comp_opens (G := G) hVc a x
  have hY := hO.Y_continuous
  refine key hO hI (A₁ := {q | G.Y q.1 q.2 ∈ O₁}) (A₂ := {q | G.Y q.1 q.2 ∈ O₂})
    (h1o.preimage hY) (h2o.preimage hY) (fun w _ p hp => hp.1) ?_ hw₀ fun p hp => ?_
  · intro w hw p hp
    have hYU := out_mem_U hO hS hdrop hw hp
    exact ⟨fun h => ⟨hp, h1t _ hYU.1 h⟩, fun h hS => h2t _ hYU.1 h hS.2⟩
  · by_cases hC : G.Y w₀ p ∈ pathComponentIn (U G η V a) x
    · exact Or.inl (h1s hC)
    · exact Or.inr (h2s _ (out_mem_U hO hS hdrop hw₀ hp) hC)

lemma sel_const (hO : G.OneShotFacts) (hS : G.Shift η) (hI : G.IndexFacts D) (hVc : Continuous V)
    (hdrop : G.Drop η V) {a : ℝ} (x : Vec n) {y z : Vec n} (h : JoinedIn (U G η V a) y z) :
    G.ind D y (Sel G (pathComponentIn (U G η V a) x) y) =
      G.ind D z (Sel G (pathComponentIn (U G η V a) x) z) := by
  obtain ⟨γ, hγ⟩ := h
  exact const_on (fun w => G.ind D w (Sel G (pathComponentIn (U G η V a) x) w))
    (fun _ hw₀ => (sel_key hO hS hI hVc hdrop x hw₀).2)
    (isConnected_range γ.continuous).isPreconnected (by rintro _ ⟨t, rfl⟩; exact hγ t) ⟨0, γ.source⟩ ⟨1, γ.target⟩

lemma comp_sub_K {a : ℝ} {x w : Vec n} (hw : w ∈ pathComponentIn (U G η V a) x) : w ∈ G.K η :=
  (mem_pc.1 hw).mem.2.1

lemma exists_min (hVc : Continuous V) {a : ℝ} {x : Vec n} (hx : x ∈ U G η V a) :
    ∃ u ∈ pathComponentIn (U G η V a) x, ∀ w ∈ pathComponentIn (U G η V a) x, V u ≤ V w := by
  set C := pathComponentIn (U G η V a) x
  have hCK : C ⊆ G.K η := fun w hw => comp_sub_K hw
  have hclK : closure C ⊆ G.K η := closure_minimal hCK (K_compact G η).isClosed
  have hxC : x ∈ C := JoinedIn.refl hx
  obtain ⟨u, hu, hmin⟩ := ((K_compact G η).of_isClosed_subset isClosed_closure hclK).exists_isMinOn
    ⟨x, subset_closure hxC⟩ hVc.continuousOn
  rw [isMinOn_iff] at hmin
  have huU : u ∈ U G η V a := ⟨hclK hu, (hmin x (subset_closure hxC)).trans_lt hx.2⟩
  refine ⟨u, ?_, fun w hw => hmin w (subset_closure hw)⟩
  by_contra huC
  obtain ⟨ε, hε, h⟩ := local_join hVc huU
  obtain ⟨b, hbC, hb⟩ := Metric.mem_closure_iff.1 hu ε hε
  exact huC ((mem_pc.1 hbC).trans (h b (hCK hbC) (by rwa [dist_comm])).symm)

lemma zero_of_min (hO : G.OneShotFacts) (hdrop : G.Drop η V) {C : Set (Vec n)} {u p : Vec n}
    (huK : u ∈ G.K η) (hmin : ∀ w ∈ C, V u ≤ V w) (hpE : p ∈ G.E u) (hY : G.Y u p ∈ C) :
    p = 0 :=
  eq_zero_of_hazard hO hpE (by linarith [out_le hdrop huK hpE, hmin _ hY])

lemma sel_min_eq (hO : G.OneShotFacts) (hdrop : G.Drop η V) {C : Set (Vec n)} {u : Vec n}
    (huK : u ∈ G.K η) (hu : u ∈ C) (hmin : ∀ w ∈ C, V u ≤ V w) (hnn : ∀ i, 0 ≤ u i) :
    Sel G C u = {0} := by
  ext p
  exact ⟨fun ⟨hpE, hpC⟩ => zero_of_min hO hdrop huK hmin hpE hpC, fun hp => by
    subst hp; exact ⟨(hO.zero_mem_E u).2 hnn, by rw [hO.Y_zero]; exact hu⟩⟩

/-- Lemma 4.5, value of the selected degree at a minimizer: a minimizer in `F = D0` is impossible
(Lemma 4.4), one outside `K⁺` has degree `0`, so degree `1` forces strict positivity. -/
lemma pos_of_ind_min (hO : G.OneShotFacts) (hS : G.Shift η) (hI : G.IndexFacts D)
    (hL : G.NoLocalMin η)
    (hV : ContDiff ℝ 1 V) (hdrop : G.Drop η V) {a : ℝ} {x u : Vec n}
    (hu : u ∈ pathComponentIn (U G η V a) x)
    (hmin : ∀ w ∈ pathComponentIn (U G η V a) x, V u ≤ V w)
    (h1 : G.ind D u (Sel G (pathComponentIn (U G η V a) x) u) = 1) : ∀ i, 0 < u i := by
  have huK : u ∈ G.K η := comp_sub_K hu
  by_contra hneg
  push Not at hneg
  obtain ⟨i, hi⟩ := hneg
  by_cases hnn : ∀ j, 0 ≤ u j
  · exfalso
    have hμi : G.mu i ≤ 0 := by
      by_contra h
      linarith [(huK i).1, hS.lt_mu i (not_le.1 h)]
    have hD0 : u ∈ G.D0 η := ⟨⟨huK, hnn⟩, i, hμi, le_antisymm hi (hnn i)⟩
    have hlm : IsLocalMinOn V (G.K η) u := by
      obtain ⟨ε, hε, h⟩ := comp_relopen hV.continuous hu
      show ∀ᶠ y in 𝓝[G.K η] u, V u ≤ V y
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      exact ⟨ε, hε, fun y hy hyK => hmin y (h y hyK hy)⟩
    exact hL.no_local_min V hV hdrop u hD0 hlm
  · push Not at hnn
    obtain ⟨j, hj⟩ := hnn
    have hSe : Sel G (pathComponentIn (U G η V a) x) u = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun p hp => ?_
      have hp0 := zero_of_min hO hdrop huK hmin hp.1 hp.2
      subst hp0
      linarith [(hO.zero_mem_E u).1 hp.1 j]
    rw [hSe, hI.ind_empty] at h1
    exact absurd h1 (by norm_num)

/-- The path component of `x` in `U_a` is bad: it meets `D_0` and has selected degree `1`. -/
def Bad (G : Game n) (D : DegreeTheory n) (η : ℝ) (V : Vec n → ℝ) (a : ℝ) (x : Vec n) : Prop :=
  x ∈ U G η V a ∧ (pathComponentIn (U G η V a) x ∩ G.D0 η).Nonempty ∧
    G.ind D x (Sel G (pathComponentIn (U G η V a) x) x) = 1

lemma bad_min_pos (hO : G.OneShotFacts) (hS : G.Shift η) (hI : G.IndexFacts D)
    (hL : G.NoLocalMin η)
    (hV : ContDiff ℝ 1 V) (hdrop : G.Drop η V) {a : ℝ} {x u : Vec n} (hb : Bad G D η V a x)
    (hu : u ∈ pathComponentIn (U G η V a) x)
    (hmin : ∀ w ∈ pathComponentIn (U G η V a) x, V u ≤ V w) : ∀ i, 0 < u i :=
  pos_of_ind_min hO hS hI hL hV hdrop hu hmin
    (by rw [← sel_const hO hS hI hV.continuous hdrop x (mem_pc.1 hu)]; exact hb.2.2)

lemma d0_le {w : Vec n} {i : Fin n} (hi : G.mu i ≤ 0) : G.d0 w ≤ w i :=
  ciInf_le (Set.finite_range _).bddBelow (⟨i, hi⟩ : {i : Fin n // G.mu i ≤ 0})

lemma d0_eq (hZ : ∃ i, G.mu i ≤ 0) (w : Vec n) : ∃ i, G.mu i ≤ 0 ∧ G.d0 w = w i := by
  obtain ⟨i₀, hi₀⟩ := hZ
  have : Nonempty {i : Fin n // G.mu i ≤ 0} := ⟨⟨i₀, hi₀⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i : {i : Fin n // G.mu i ≤ 0} => w i.1)
  exact ⟨i.1, i.2, hi.symm⟩

lemma d0_cont (hZ : ∃ i, G.mu i ≤ 0) : Continuous G.d0 := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  obtain ⟨i, hi, hx⟩ := d0_eq hZ x
  obtain ⟨j, hj, hy⟩ := d0_eq hZ y
  have h3 := abs_le.1 (by simpa [Real.dist_eq] using dist_le_pi_dist x y i : |x i - y i| ≤ _)
  have h4 := abs_le.1 (by simpa [Real.dist_eq] using dist_le_pi_dist x y j : |x j - y j| ≤ _)
  rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
  constructor <;> linarith [d0_le (w := x) hj, d0_le (w := y) hi]

lemma pos_coords (hS : G.Shift η) {w : Vec n} (hwK : w ∈ G.K η) (hd : 0 < G.d0 w) : ∀ i, 0 < w i := fun i => by
  by_cases hi : G.mu i ≤ 0
  · exact hd.trans_le (d0_le hi)
  · linarith [hS.lt_mu i (not_le.1 hi), (hwK i).1]

lemma coord_lb {δ₀ m : ℝ} (hδμ : ∀ k, 0 < G.mu k → δ₀ < G.mu k - η) {w : Vec n} (hwK : w ∈ G.K η)
    (hm : m ≤ δ₀) (hd : m ≤ G.d0 w) : ∀ i, m ≤ w i := fun i => by
  by_cases hi : G.mu i ≤ 0
  · exact hd.trans (d0_le hi)
  · linarith [hδμ i (not_le.1 hi), (hwK i).1]

lemma D0_nonempty (hO : G.OneShotFacts) (hS : G.Shift η) (hZ : ∃ i, G.mu i ≤ 0) : (G.D0 η).Nonempty := by
  obtain ⟨i₀, hi₀⟩ := hZ
  have hB := hO.B_ge_one
  refine ⟨Function.update (fun _ => G.B) i₀ 0, ⟨fun j => ?_, fun j => ?_⟩, i₀, hi₀, by simp⟩
  · rcases eq_or_ne j i₀ with rfl | h
    · simp only [Function.update_self]; exact ⟨by linarith [hS.pos], by linarith⟩
    · simp only [Function.update_of_ne h]; exact ⟨by linarith [(hO.mu_bounds j).2, hS.pos], le_rfl⟩
  · rcases eq_or_ne j i₀ with rfl | h
    · simp only [Function.update_self, le_refl]
    · simp only [Function.update_of_ne h]; linarith

lemma bad_top (hO : G.OneShotFacts) (hS : G.Shift η) (hI : G.IndexFacts D) (hVc : Continuous V)
    (hZ : ∃ i, G.mu i ≤ 0) : ∃ a x, Bad G D η V a x := by
  obtain ⟨x, hx⟩ := D0_nonempty hO hS hZ
  have hxK : x ∈ G.K η := hx.1.1
  obtain ⟨wM, -, hmax⟩ := (K_compact G η).exists_isMaxOn ⟨x, hxK⟩ hVc.continuousOn
  rw [isMaxOn_iff] at hmax
  have hUK : ∀ y ∈ G.K η, y ∈ U G η V (V wM + 1) :=
    fun y hy => ⟨hy, by linarith [hmax y hy]⟩
  have hjoin : ∀ y ∈ G.K η, y ∈ pathComponentIn (U G η V (V wM + 1)) x := fun y hy =>
    JoinedIn.of_segment_subset (fun z hz => hUK z ((K_convex G η).segment_subset hxK hy hz))
  refine ⟨V wM + 1, x, hUK x hxK, ⟨x, hjoin x hxK, hx⟩, ?_⟩
  have hSe : Sel G (pathComponentIn (U G η V (V wM + 1)) x) x = G.E x :=
    Set.ext fun p => ⟨fun hp => hp.1, fun hp => ⟨hp, hjoin _ (box hO hS hxK hp)⟩⟩
  rw [hSe]
  exact hI.ind_E x

lemma bad_bdd (hVc : Continuous V) (hK : (G.K η).Nonempty) :
    BddBelow {a | ∃ x, Bad G D η V a x} := by
  obtain ⟨wm, -, hmin⟩ := (K_compact G η).exists_isMinOn hK hVc.continuousOn
  rw [isMinOn_iff] at hmin
  exact ⟨V wm, fun a ⟨x, hx⟩ => by linarith [hmin x hx.1.1, hx.1.2]⟩

/-- Lemma 5.2: the infimum level has no bad component. -/
lemma no_bad_at_inf (hO : G.OneShotFacts) (hS : G.Shift η) (hI : G.IndexFacts D)
    (hL : G.NoLocalMin η)
    (hV : ContDiff ℝ 1 V) (hdrop : G.Drop η V) (hbdd : BddBelow {a | ∃ x, Bad G D η V a x})
    {x : Vec n} (hb : Bad G D η V (sInf {a | ∃ x, Bad G D η V a x}) x) : False := by
  have hVc : Continuous V := hV.continuous
  set a := sInf {a | ∃ x, Bad G D η V a x} with ha
  obtain ⟨u, hu, hmin⟩ := exists_min hVc hb.1
  have hpos := bad_min_pos hO hS hI hL hV hdrop hb hu hmin
  obtain ⟨v, hvC, hvD⟩ := hb.2.1
  obtain ⟨γ, hγ⟩ : JoinedIn (U G η V a) u v := (mem_pc.1 hu).symm.trans (mem_pc.1 hvC)
  obtain ⟨tm, -, htm⟩ := (isCompact_univ : IsCompact (Set.univ : Set unitInterval)).exists_isMaxOn
    Set.univ_nonempty (hVc.comp γ.continuous).continuousOn
  rw [isMaxOn_iff] at htm
  have hb_lt : (V (γ tm) + a) / 2 < a := by linarith [(hγ tm).2]
  have hub : JoinedIn (U G η V ((V (γ tm) + a) / 2)) u v :=
    ⟨γ, fun t => ⟨(hγ t).1, by
      have h : V (γ t) ≤ V (γ tm) := htm t (Set.mem_univ _)
      linarith [(hγ tm).2]⟩⟩
  have huU := hub.mem.1
  have hbad : Bad G D η V ((V (γ tm) + a) / 2) u :=
    ⟨huU, ⟨v, hub, hvD⟩, by
      rw [sel_min_eq hO hdrop huU.1 (JoinedIn.refl huU)
        (fun w hw => hmin w ((mem_pc.1 hu).trans ((mem_pc.1 hw).mono (U_mono hb_lt.le))))
        fun i => (hpos i).le]
      exact (hI.ind_zero_of_pos u hpos).2⟩
  have := csInf_le hbdd ⟨u, hbad⟩
  rw [← ha] at this
  linarith

/-- `S'(w) = {p ∈ E(w) \ {0} | Y(w,p) ∈ C}`. -/
def Sel' (G : Game n) (C : Set (Vec n)) (w : Vec n) : Set (Vec n) :=
  {p | p ∈ G.E w ∧ p ≠ 0 ∧ G.Y w p ∈ C}

/-- The set `W` of Lemma 5.3 for the level `b`. -/
def Wset (G : Game n) (η : ℝ) (V : Vec n → ℝ) (b : ℝ) : Set (Vec n) :=
  {w | w ∈ G.K η ∧ (∀ i, 0 < w i) ∧ ∀ p ∈ G.E w, p ≠ 0 → V (G.Y w p) < b}

lemma nu_key (hO : G.OneShotFacts) (hS : G.Shift η) (hI : G.IndexFacts D) (hVc : Continuous V) (b : ℝ)
    (x : Vec n) {w₀ : Vec n} (hw₀ : w₀ ∈ Wset G η V b) :
    G.IsolatedIn w₀ (Sel' G (pathComponentIn (U G η V b) x) w₀) ∧
      ∀ᶠ w in 𝓝 w₀, w ∈ Wset G η V b → G.ind D w (Sel' G (pathComponentIn (U G η V b) x) w) =
        G.ind D w₀ (Sel' G (pathComponentIn (U G η V b) x) w₀) := by
  set C := pathComponentIn (U G η V b) x
  obtain ⟨O₁, O₂, h1o, h2o, h1s, h1t, h2s, h2t⟩ := comp_opens (G := G) hVc b x
  obtain ⟨m, hm, hmw⟩ : ∃ m > 0, ∀ i, m ≤ w₀ i := by
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min w₀
      exact ⟨w₀ i₀, hw₀.2.1 i₀, hi₀⟩
  obtain ⟨h, hh, hlb⟩ := haz_lb hO (half_pos hm)
  set N : Set (Vec n) := {w | ∀ i, m / 2 < w i}
  have hNo : IsOpen N := by
    simp only [N, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hw₀N : w₀ ∈ N := fun i => by linarith [hmw i]
  have hY := hO.Y_continuous
  have hH : Continuous (fun q : Vec n × Vec n => hazard q.2) := by
    unfold hazard contProb; fun_prop
  set A₁ : Set (Vec n × Vec n) := {q | h / 2 < hazard q.2 ∧ G.Y q.1 q.2 ∈ O₁}
  set A₂ : Set (Vec n × Vec n) := {q | hazard q.2 < h / 2} ∪ {q | G.Y q.1 q.2 ∈ O₂}
  have hA : ∀ w ∈ Wset G η V b ∩ N, ∀ p ∈ G.E w,
      ((w, p) ∈ A₁ → p ∈ Sel' G C w) ∧ ((w, p) ∈ A₂ → p ∉ Sel' G C w) := by
    rintro w ⟨hwW, hwN⟩ p hp
    refine ⟨fun ⟨hq, hO1⟩ => ⟨hp, ?_, h1t _ (box hO hS hwW.1 hp) hO1⟩, ?_⟩
    · rintro rfl
      rw [hO.hazard_zero] at hq
      linarith
    · rintro (hq | hO2) ⟨-, hp0, hC⟩
      · have hq' : hazard p < h / 2 := hq
        linarith [hlb w (fun i => (hwN i).le) p hp hp0]
      · exact h2t _ (box hO hS hwW.1 hp) hO2 hC
  have hcov : ∀ p ∈ G.E w₀, (w₀, p) ∈ A₁ ∨ (w₀, p) ∈ A₂ := by
    intro p hp
    by_cases hp0 : p = 0
    · subst hp0
      exact Or.inr (Or.inl (by show hazard (0 : Vec n) < h / 2; rw [hO.hazard_zero]; linarith))
    · have hq := hlb w₀ (fun i => (hw₀N i).le) p hp hp0
      by_cases hC : G.Y w₀ p ∈ C
      · exact Or.inl ⟨by linarith, h1s hC⟩
      · exact Or.inr (Or.inr (h2s _ ⟨box hO hS hw₀.1 hp, hw₀.2.2 p hp hp0⟩ hC))
  obtain ⟨hiso, hev⟩ := key hO hI (S := Sel' G C) (Wd := Wset G η V b ∩ N)
    ((isOpen_lt continuous_const hH).inter (h1o.preimage hY))
    ((isOpen_lt hH continuous_const).union (h2o.preimage hY))
    (fun w _ p hp => hp.1) hA ⟨hw₀, hw₀N⟩ hcov
  refine ⟨hiso, ?_⟩
  filter_upwards [hev, hNo.mem_nhds hw₀N] with w hw hwN hwW using hw ⟨hwW, hwN⟩

end TopologyAux

open TopologyAux Topology in
/-- Proposition 5.4: if some `μ_i ≤ 0`, no `C^1` function satisfies the drop inequality. -/
theorem Game.no_potential (G : Game n) (D : DegreeTheory n) {η : ℝ} (hS : G.Shift η)
    (hO : G.OneShotFacts) (hI : G.IndexFacts D) (hL : G.NoLocalMin η) (hZ : ∃ i, G.mu i ≤ 0)
    (V : Vec n → ℝ) (hV : ContDiff ℝ 1 V) (hdrop : G.Drop η V) (hC : G.CollarFact η V) :
    False := by
  have hVc : Continuous V := hV.continuous
  obtain ⟨δ₀, c₀, hδ₀, hc₀, hδμ, hcol⟩ := hC.collar
  obtain ⟨h₀, hh₀, hhlb⟩ := haz_lb hO (half_pos hδ₀)
  -- the first bad level `as` (Lemma 5.2) and a bad level `a` slightly above it
  obtain ⟨a₀, x₀, hb₀⟩ := bad_top (D := D) hO hS hI hVc hZ
  have hne : {a | ∃ x, Bad G D η V a x}.Nonempty := ⟨a₀, x₀, hb₀⟩
  have hbdd := bad_bdd (D := D) hVc ((D0_nonempty hO hS hZ).imp fun w hw => hw.1.1)
  set as := sInf {a | ∃ x, Bad G D η V a x} with has
  obtain ⟨a, ⟨x, hbx⟩, ha⟩ := exists_lt_of_csInf_lt hne
    (lt_add_of_pos_right as (lt_min hh₀ (mul_pos hc₀ hδ₀)))
  have has_le : as ≤ a := csInf_le hbdd ⟨x, hbx⟩
  have ha1 : a < as + h₀ := ha.trans_le (by linarith [min_le_left h₀ (c₀ * δ₀)])
  have ha2 : a < as + c₀ * δ₀ := ha.trans_le (by linarith [min_le_right h₀ (c₀ * δ₀)])
  -- a minimizer `u` of `V` over the bad component `C_a`; it is strictly positive
  obtain ⟨u, hu, hmin⟩ := exists_min hVc hbx.1
  have hpos := bad_min_pos hO hS hI hL hV hdrop hbx hu hmin
  have huK : u ∈ G.K η := comp_sub_K hu
  have huU : u ∈ U G η V a := (mem_pc.1 hu).mem.2
  have hxu : JoinedIn (U G η V a) x u := hu
  have hd0u_pos : 0 < G.d0 u := by
    obtain ⟨i, -, hi⟩ := d0_eq hZ u
    rw [hi]; exact hpos i
  -- Step (1): `d_0(u) > δ₀`
  have hstep1 : δ₀ < G.d0 u := by
    by_contra hle
    obtain ⟨γ, t₁, hγc, hγ0, -, -, ht₁1, hγA, -, hγV, -, hγlow⟩ :=
      hcol u ⟨huK, fun i => (hpos i).le⟩ hd0u_pos (not_lt.1 hle)
    have hj := joined_seg (F := U G η V a) hγ0 rfl zero_le_one hγc.continuousOn
      fun t ht => ⟨(hγA t ht).1, (hγV t ht).trans_lt huU.2⟩
    have h1 := hmin (γ 1) (hxu.trans hj)
    have h2 := hγlow 1 ⟨ht₁1.le, le_rfl⟩
    have h3 := mul_pos hc₀ hd0u_pos
    linarith
  -- Step (2): a path in `C_a` from `u` to `D_0`, stopped at the first point with `d_0 = δ₀`
  obtain ⟨v, hvC, hvD⟩ := hbx.2.1
  obtain ⟨γ₀, hγ₀⟩ : JoinedIn (U G η V a) u v := hxu.symm.trans hvC
  set f : ℝ → ℝ := fun t => G.d0 (γ₀.extend t) with hfdef
  have hfc : Continuous f := (d0_cont hZ).comp γ₀.continuous_extend
  have hvd : G.d0 v ≤ 0 := by
    obtain ⟨-, i, hi, hvi⟩ := hvD
    exact (d0_le hi).trans hvi.le
  set T := {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ f t ≤ δ₀} with hTdef
  have hT1 : (1 : ℝ) ∈ T :=
    ⟨⟨zero_le_one, le_rfl⟩, by simpa [f, Path.extend_one] using hvd.trans hδ₀.le⟩
  have hTbdd : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
  set th := sInf T with hthdef
  have hthT : th ∈ T := (isClosed_Icc.inter (isClosed_le hfc continuous_const)).csInf_mem
    ⟨1, hT1⟩ hTbdd
  have hbefore : ∀ t, 0 ≤ t → t < th → δ₀ < f t := fun t ht0 htth => by
    by_contra hc
    linarith [csInf_le hTbdd ⟨⟨ht0, by linarith [hthT.1.2]⟩, not_lt.1 hc⟩]
  have hf0 : f 0 = G.d0 u := by simp [f]
  have hth0 : 0 < th := hthT.1.1.lt_of_ne fun h => by
    have := hthT.2
    rw [← h, hf0] at this
    linarith
  have hfth : f th = δ₀ := le_antisymm hthT.2 <|
    ge_of_tendsto (hfc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [Ioo_mem_nhdsLT hth0] with t ht using (hbefore t ht.1.le ht.2).le)
  set whit := γ₀.extend th with hwhitdef
  have hwhitU : whit ∈ U G η V a := extend_mem γ₀ hγ₀ th
  have hwhit_lb : ∀ i, δ₀ ≤ whit i := coord_lb hδμ hwhitU.1 le_rfl hfth.ge
  have hd0whit : G.d0 whit = δ₀ := hfth
  obtain ⟨γ₂, t₁, hγc, hγ0, hγ1, ht₁0, ht₁1, hγA, hγpos, hγV, hγd, hγlow⟩ :=
    hcol whit ⟨hwhitU.1, fun i => hδ₀.le.trans (hwhit_lb i)⟩ (hd0whit ▸ hδ₀) hd0whit.le
  rw [hd0whit] at hγd hγlow
  have hlow : ∀ t ∈ Set.Icc t₁ 1, V (γ₂ t) < as := fun t ht => by
    linarith [hγlow t ht, hwhitU.2]
  have hvsU : γ₂ 1 ∈ U G η V as :=
    ⟨(hγA 1 ⟨zero_le_one, le_rfl⟩).1, hlow 1 ⟨ht₁1.le, le_rfl⟩⟩
  -- the component `C` of `U_as` containing `γ₂([t₁,1])`; it is not bad
  set C := pathComponentIn (U G η V as) (γ₂ 1) with hCdef
  have hnotbad : G.ind D (γ₂ 1) (Sel G C (γ₂ 1)) ≠ 1 := fun h1 =>
    no_bad_at_inf hO hS hI hL hV hdrop hbdd (x := γ₂ 1)
      ⟨hvsU, ⟨γ₂ 1, JoinedIn.refl hvsU, hγ1⟩, h1⟩
  set t' := (t₁ + 1) / 2 with ht'def
  have ht'1 : t' < 1 := by linarith
  have ht₁t' : t₁ < t' := by linarith
  have hw'C : γ₂ t' ∈ C := (joined_seg (F := U G η V as) rfl rfl ht'1.le hγc.continuousOn
    fun t ht => ⟨(hγA t ⟨by linarith [ht.1], ht.2⟩).1, hlow t ⟨by linarith [ht.1], ht.2⟩⟩).symm
  have hw'pos : ∀ i, 0 < γ₂ t' i :=
    pos_coords hS (hγA t' ⟨by linarith, ht'1.le⟩).1 (hγpos t' ⟨by linarith, ht'1⟩)
  -- `C ⊆ C_a`, so `V ≥ V u` on `C`
  have huw : JoinedIn (U G η V a) u whit :=
    joined_seg (γ := γ₀.extend) γ₀.extend_zero rfl hth0.le γ₀.continuous_extend.continuousOn
      fun t _ => extend_mem γ₀ hγ₀ t
  have hwv : JoinedIn (U G η V a) whit (γ₂ 1) := joined_seg hγ0 rfl zero_le_one hγc.continuousOn
    fun t ht => ⟨(hγA t ht).1, (hγV t ht).trans_lt hwhitU.2⟩
  have hCmin : ∀ w ∈ C, V u ≤ V w := fun w hw =>
    hmin w (((hxu.trans huw).trans hwv).trans ((mem_pc.1 hw).mono (U_mono has_le)))
  -- Steps (3)-(4): the path `γ₀|[0,th]` followed by `γ₂|[0,t']` lies in `W`
  set Γ := γ₀.extend '' Set.Icc 0 th ∪ γ₂ '' Set.Icc 0 t' with hΓdef
  have hΓpc : IsPreconnected Γ :=
    IsPreconnected.union whit ⟨th, ⟨hth0.le, le_rfl⟩, rfl⟩ ⟨0, ⟨le_rfl, by linarith⟩, hγ0⟩
      (isPreconnected_Icc.image _ γ₀.continuous_extend.continuousOn)
      (isPreconnected_Icc.image _ hγc.continuousOn)
  have hΓW : Γ ⊆ Wset G η V as := by
    rintro w (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · have hwU := extend_mem γ₀ hγ₀ t
      have hlb := coord_lb hδμ hwU.1 le_rfl (show δ₀ ≤ f t from by
        rcases ht.2.lt_or_eq with h | h
        · exact (hbefore t ht.1 h).le
        · rw [h]; exact hfth.ge)
      refine ⟨hwU.1, fun i => hδ₀.trans_le (hlb i), fun p hp hp0 => ?_⟩
      linarith [hhlb _ (fun i => by linarith [hlb i]) p hp hp0, out_le hdrop hwU.1 hp, hwU.2]
    · have hwA := hγA t ⟨ht.1, by linarith [ht.2]⟩
      rcases le_or_gt t t₁ with htt | htt
      · have hlb := coord_lb hδμ hwA.1 (by linarith) (hγd t ⟨ht.1, htt⟩)
        refine ⟨hwA.1, fun i => by linarith [hlb i], fun p hp hp0 => ?_⟩
        linarith [hhlb _ hlb p hp hp0, out_le hdrop hwA.1 hp, hγV t ⟨ht.1, by linarith [ht.2]⟩,
          hwhitU.2]
      · refine ⟨hwA.1, pos_coords hS hwA.1 (hγpos t ⟨ht.1, by linarith [ht.2]⟩), fun p hp hp0 => ?_⟩
        linarith [out_le hdrop hwA.1 hp, hazard_nonneg hO hp,
          hlow t ⟨htt.le, by linarith [ht.2]⟩]
  -- Step (5): `D'_C(u) = 0` but `D'_C(w') = -1`
  have hu_Γ : u ∈ Γ := Or.inl ⟨0, ⟨le_rfl, hth0.le⟩, γ₀.extend_zero⟩
  have hw'_Γ : γ₂ t' ∈ Γ := Or.inr ⟨t', ⟨by linarith, le_rfl⟩, rfl⟩
  have hνeq := const_on (fun w => G.ind D w (Sel' G C w))
    (fun w₀ hw₀ => (nu_key hO hS hI hVc as (γ₂ 1) hw₀).2) hΓpc hΓW hu_Γ hw'_Γ
  have hνu : G.ind D u (Sel' G C u) = 0 := by
    rw [show Sel' G C u = ∅ from Set.eq_empty_of_forall_notMem fun p hp =>
      hp.2.1 (zero_of_min hO hdrop huK hCmin hp.1 hp.2.2), hI.ind_empty]
  have hiso' := (nu_key hO hS hI hVc as (γ₂ 1) (hΓW hw'_Γ)).1
  have hiso0 := hI.ind_zero_of_pos (γ₂ t') hw'pos
  have hsplit : Sel G C (γ₂ t') = Sel' G C (γ₂ t') ∪ {0} := by
    ext p
    by_cases hp0 : p = 0
    · subst hp0
      simp [Sel, Sel', (hO.zero_mem_E _).2 fun i => (hw'pos i).le, hO.Y_zero, hw'C]
    · simp [Sel, Sel', hp0]
  have hunion := hI.ind_union (γ₂ t') _ _ hiso' hiso0.1
    (Set.disjoint_singleton_right.2 fun h => h.2.1 rfl)
  rw [sel_const hO hS hI hVc hdrop (γ₂ 1) hw'C, hsplit, hunion, hiso0.2, ← hνeq, hνu] at hnotbad
  exact hnotbad (by norm_num)

end QG
