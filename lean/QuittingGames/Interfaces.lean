import QuittingGames.Basic

/-!
# Interfaces between the modules
Each structure is a contract proved in one file (`Game.oneShotFacts`, `indexFacts`, `soloGrad`,
`noLocalMin`, `collarFact`) and used as a hypothesis elsewhere; `Main.lean` discharges them all.
Section and lemma numbers refer to `paper/quitting_existence.tex`.
-/

open Finset

noncomputable section

namespace QG

variable {n : ℕ}

namespace Game

variable (G : Game n)

/-- `V` decreases by at least the hazard along every one-shot equilibrium in `K`
(equation (drop), Section 3.3). -/
def Drop (η : ℝ) (V : Vec n → ℝ) : Prop :=
  ∀ w ∈ G.K η, ∀ p ∈ G.E w, hazard p ≤ V w - V (G.Y w p)

/-- Facts about one-shot games (Sections 2–4 of the paper: Lemmas 3.1, 3.2, 3.4, 4.2 and the solo
stage of Lemma 4.3). Proved for normalized games with at least two players. -/
structure OneShotFacts : Prop where
  norm : G.Normalized
  B_ge_one : 1 ≤ G.B
  r_bound : ∀ S i, |G.r S i| ≤ G.B - 1
  c_bound : ∀ i, |G.c i| ≤ G.B - 1
  /-- `Y_i = p_i b_i + (1 - p_i)(A_i + (1 - Q_i) w_i)` (equation (affine)). -/
  Y_decomp : ∀ w p i, G.Y w p i = p i * G.quitPay p i + (1 - p i) * G.contPay w p i
  quitPay_update : ∀ p i t, G.quitPay (Function.update p i t) i = G.quitPay p i
  contTerm_update : ∀ p i t, G.contTerm (Function.update p i t) i = G.contTerm p i
  rivalQ_update : ∀ (p : Vec n) i t, rivalQ (Function.update p i t) i = rivalQ p i
  contProb_split : ∀ (p : Vec n) i, contProb p = (1 - p i) * (1 - rivalQ p i)
  probSet_sum : ∀ p : Vec n,
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.Nonempty), probSet p S = hazard p
  /-- Equation (eqpayoff). -/
  Y_eq_max : ∀ w, ∀ p ∈ G.E w, ∀ i, G.Y w p i = max (G.quitPay p i) (G.contPay w p i)
  E_mixed : ∀ w, ∀ p ∈ G.E w, IsMixed p
  quitPay_bound : ∀ p, IsMixed p → ∀ i, |G.quitPay p i| ≤ G.B - 1
  contTerm_bound : ∀ p, IsMixed p → ∀ i, |G.contTerm p i| ≤ (G.B - 1) * rivalQ p i
  stagePay_bound : ∀ p, IsMixed p → ∀ i, |G.stagePay p i| ≤ (G.B - 1) * hazard p
  rivalQ_mem : ∀ p : Vec n, IsMixed p → ∀ i, 0 ≤ rivalQ p i ∧ rivalQ p i ≤ 1
  hazard_mem : ∀ p : Vec n, IsMixed p → 0 ≤ hazard p ∧ hazard p ≤ 1
  rivalQ_le_hazard : ∀ p : Vec n, IsMixed p → ∀ i, rivalQ p i ≤ hazard p
  /-- Lemma 3.4: `q ≤ Q_i + Q_k`. -/
  hazard_le_rivalQ_add : ∀ p : Vec n, IsMixed p → ∀ i k, i ≠ k → hazard p ≤ rivalQ p i + rivalQ p k
  /-- `μ_i` is finite: `-(B-1) ≤ μ_i ≤ B-1`. -/
  mu_bounds : ∀ i, -(G.B - 1) ≤ G.mu i ∧ G.mu i ≤ G.B - 1
  mu_le_of : ∀ i p, IsMixed p → 0 < rivalQ p i → G.mu i ≤ max (G.condPay p i) (G.quitPay p i)
  mu_approx : ∀ i, ∀ θ > 0, ∃ p, IsMixed p ∧ 0 < rivalQ p i ∧
    max (G.condPay p i) (G.quitPay p i) ≤ G.mu i + θ
  /-- Lemma 3.1: `μ_k ≤ max(R_ki, 0)`. -/
  mu_le_max : ∀ k i, k ≠ i → G.mu k ≤ max (G.R k i) 0
  /-- Lemma 3.2 (invariant box): any lower bound `μ_i - η` with `η ≥ 0`. -/
  box_inv : ∀ η : ℝ, 0 ≤ η → ∀ w ∈ G.K η, ∀ p ∈ G.E w, G.Y w p ∈ G.K η
  zero_mem_E : ∀ w, (0 : Vec n) ∈ G.E w ↔ ∀ i, 0 ≤ w i
  Y_zero : ∀ w, G.Y w 0 = w
  hazard_zero : hazard (0 : Vec n) = 0
  hazard_pos : ∀ p : Vec n, IsMixed p → p ≠ 0 → 0 < hazard p
  /-- Lemma 4.2 (hazard of nontrivial equilibria). -/
  hazard_lb : ∀ m : ℝ, 0 < m → ∀ w : Vec n, (∀ i, m ≤ w i) → ∀ p ∈ G.E w, p ≠ 0 →
    min (1 / 2) (m / (4 * G.B)) ≤ hazard p
  /-- The solo stage used in Lemma 4.3. -/
  solo : ∀ w : Vec n, ∀ i, w i = 0 → (∀ k, k ≠ i → 0 < w k) → ∃ τ₀ > 0, ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    Pi.single i τ ∈ G.E w ∧ hazard (Pi.single i τ : Vec n) = τ ∧
      G.Y w (Pi.single i τ) = w + τ • (G.Rcol i - w)
  E_graph_closed : IsClosed {q : Vec n × Vec n | q.2 ∈ G.E q.1}
  Y_continuous : Continuous (fun q : Vec n × Vec n => G.Y q.1 q.2)
  gain_continuous : ∀ i, Continuous (fun q : Vec n × Vec n => G.gain q.1 q.2 i)

/-- Degree-theoretic facts about one-shot equilibria (Lemma 4.1 and Nash existence). -/
structure IndexFacts (D : DegreeTheory n) : Prop where
  E_nonempty : ∀ w, (G.E w).Nonempty
  exists_isolates : ∀ w S, G.IsolatedIn w S → ∃ O, G.Isolates w S O
  ind_eq : ∀ w S O, G.Isolates w S O → G.ind D w S = D.deg (G.fmap w) O
  ind_E : ∀ w, G.ind D w (G.E w) = 1
  ind_empty : ∀ w, G.ind D w ∅ = 0
  ind_union : ∀ w S₁ S₂, G.IsolatedIn w S₁ → G.IsolatedIn w S₂ → Disjoint S₁ S₂ →
    G.ind D w (S₁ ∪ S₂) = G.ind D w S₁ + G.ind D w S₂
  ind_zero_of_pos : ∀ w : Vec n, (∀ i, 0 < w i) → G.IsolatedIn w {0} ∧ G.ind D w {0} = 1
  deg_locally_const : ∀ (w₀ : Vec n) (O : Set (Vec n)), IsOpen O → O ⊆ Omega0 n →
    (∀ p ∈ frontier O, p ∉ G.E w₀) →
    ∀ᶠ w in nhds w₀, (∀ p ∈ frontier O, p ∉ G.E w) ∧ D.deg (G.fmap w) O = D.deg (G.fmap w₀) O

/-- Lemma 4.3 (solo inequality), as a gradient bound along the solo stage; it holds for every
shift `η`. -/
structure SoloGrad (η : ℝ) : Prop where
  solo_grad : ∀ V : Vec n → ℝ, ContDiff ℝ 1 V → G.Drop η V →
    ∀ w ∈ G.Aset η, ∀ i, w i = 0 → 1 ≤ fderiv ℝ V w (w - G.Rcol i)

/-- Lemma 4.4: no point of `F = D0` is a local minimizer of `V` on `K`. -/
structure NoLocalMin (η : ℝ) : Prop where
  no_local_min : ∀ V : Vec n → ℝ, ContDiff ℝ 1 V → G.Drop η V →
    ∀ w ∈ G.D0 η, ¬ IsLocalMinOn V (G.K η) w

/-- Lemma 5.1 (boundary collar) for a given `V`. -/
structure CollarFact (η : ℝ) (V : Vec n → ℝ) : Prop where
  collar : ∃ δ₀ c₀ : ℝ, 0 < δ₀ ∧ 0 < c₀ ∧ (∀ k, 0 < G.mu k → δ₀ < G.mu k - η) ∧
    ∀ w ∈ G.Aset η, 0 < G.d0 w → G.d0 w ≤ δ₀ →
      ∃ (γ : ℝ → Vec n) (t₁ : ℝ), Continuous γ ∧ γ 0 = w ∧ γ 1 ∈ G.D0 η ∧ 0 ≤ t₁ ∧ t₁ < 1 ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ G.Aset η) ∧
        (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < G.d0 (γ t)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, V (γ t) ≤ V w) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) t₁, G.d0 w / 2 ≤ G.d0 (γ t)) ∧
        (∀ t ∈ Set.Icc t₁ 1, V (γ t) ≤ V w - c₀ * G.d0 w)

end Game

end QG
