import Mathlib

/-!
# Quitting games: shared definitions (players `Fin n`, vectors `Vec n = Fin n → ℝ`, sup norm)
Definitions only; section and lemma numbers refer to `paper/quitting_existence.tex`.
-/

open Finset

noncomputable section

namespace QG

/-- Vectors indexed by players (sup norm). -/
abbrev Vec (n : ℕ) := Fin n → ℝ

/-- A quitting game with player set `Fin n`. -/
structure Game (n : ℕ) where
  /-- `r S i`: payoff of player `i` when exactly the (nonempty) set `S` quits. -/
  r : Finset (Fin n) → Fin n → ℝ
  /-- `c i`: payoff of player `i` if nobody ever quits. -/
  c : Fin n → ℝ

variable {n : ℕ}

/-! ## Probabilities of a one-stage profile -/

/-- Probability that exactly the set `S` quits when player `j` quits with probability `p j`. -/
def probSet (p : Vec n) (S : Finset (Fin n)) : ℝ :=
  (∏ j ∈ S, p j) * ∏ j ∈ univ \ S, (1 - p j)

/-- Probability that nobody quits. -/
def contProb (p : Vec n) : ℝ := ∏ j, (1 - p j)

/-- Probability that somebody quits (the hazard `q(p)`). -/
def hazard (p : Vec n) : ℝ := 1 - contProb p

/-- All quitting probabilities lie in `[0,1]`. -/
def IsMixed (p : Vec n) : Prop := ∀ j, 0 ≤ p j ∧ p j ≤ 1

/-- Probability that exactly the set `T` (a subset of `univ.erase i`) of the rivals of `i` quits. -/
def rivalProb (p : Vec n) (i : Fin n) (T : Finset (Fin n)) : ℝ :=
  (∏ j ∈ T, p j) * ∏ j ∈ (univ.erase i) \ T, (1 - p j)

/-- `Q_i(p_{-i})`: probability that some rival of `i` quits. -/
def rivalQ (p : Vec n) (i : Fin n) : ℝ := 1 - ∏ j ∈ univ.erase i, (1 - p j)

namespace Game

variable (G : Game n)

/-- Normalization `r_i({i}) = 0`. -/
def Normalized : Prop := ∀ i, G.r {i} i = 0

/-- The normalized game: subtract `r_i({i})` from every payoff of player `i` (including `c i`). -/
def normalize : Game n where
  r S i := G.r S i - G.r {i} i
  c i := G.c i - G.r {i} i

/-- A payoff bound: `|r S i| ≤ B - 1` and `|c i| ≤ B - 1` (see `Interfaces.lean`). -/
def B : ℝ := 1 + (∑ S : Finset (Fin n), ∑ i, |G.r S i|) + ∑ i, |G.c i|

/-- `R k i = r_k({i})`: payoff of `k` when `i` quits alone. -/
def R (k i : Fin n) : ℝ := G.r {i} k

/-- `N k i = r_k({k,i})`. -/
def N (k i : Fin n) : ℝ := G.r {k, i} k

/-- The column `R e_i = r({i})`: the payoff vector when `i` quits alone. -/
def Rcol (i : Fin n) : Vec n := fun k => G.r {i} k

/-- Expected payoff of `i` from somebody quitting at a stage where `p` is played. -/
def stagePay (p : Vec n) (i : Fin n) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.Nonempty), probSet p S * G.r S i

/-- One-shot payoff `Y(w,p)` with continuation payoff `w`. -/
def Y (w p : Vec n) : Vec n := fun i => G.stagePay p i + contProb p * w i

/-- `A_i(p_{-i})`: payoff of `i` from rivals quitting while `i` continues (not divided by `Q_i`). -/
def contTerm (p : Vec n) (i : Fin n) : ℝ :=
  ∑ T ∈ (univ.erase i).powerset.filter (fun T => T.Nonempty), rivalProb p i T * G.r T i

/-- `b_i(p_{-i})`: payoff of `i` from quitting. -/
def quitPay (p : Vec n) (i : Fin n) : ℝ :=
  ∑ T ∈ (univ.erase i).powerset, rivalProb p i T * G.r (insert i T) i

/-- Payoff of `i` from continuing, given continuation payoff `w`: `A_i + (1 - Q_i) w_i`. -/
def contPay (w p : Vec n) (i : Fin n) : ℝ := G.contTerm p i + (1 - rivalQ p i) * w i

/-- `d_i(w,p)`: quitting minus continuing. -/
def gain (w p : Vec n) (i : Fin n) : ℝ := G.quitPay p i - G.contPay w p i

/-- One-shot (Nash) equilibria of `G(w)` (payoff is affine in `p i`). -/
def E (w : Vec n) : Set (Vec n) :=
  {p | IsMixed p ∧ ∀ i, (0 < p i → 0 ≤ G.gain w p i) ∧ (p i < 1 → G.gain w p i ≤ 0)}

/-- `a_i = A_i / Q_i`. -/
def condPay (p : Vec n) (i : Fin n) : ℝ := G.contTerm p i / rivalQ p i

/-- The stationary threshold `μ_i`: infimum of `max(a_i, b_i)` over mixed `p` with `Q_i(p) > 0`. -/
def mu (i : Fin n) : ℝ :=
  sInf ((fun p => max (G.condPay p i) (G.quitPay p i)) '' {p | IsMixed p ∧ 0 < rivalQ p i})

/-- The box `K = ∏_i [λ_i, B]` with `λ_i = μ_i - η` (Lemma 3.2: invariant for any lower bound `≤ μ`). -/
def K (η : ℝ) : Set (Vec n) := {w | ∀ i, G.mu i - η ≤ w i ∧ w i ≤ G.B}

/-- `A = K ∩ ℝ^I_{≥0}` (the paper's `K⁺`). -/
def Aset (η : ℝ) : Set (Vec n) := {w | w ∈ G.K η ∧ ∀ i, 0 ≤ w i}

/-- `D_0` (the paper's `F`): points of `A` with a zero coordinate `i` such that `μ_i ≤ 0`. -/
def D0 (η : ℝ) : Set (Vec n) := {w | w ∈ G.Aset η ∧ ∃ i, G.mu i ≤ 0 ∧ w i = 0}

/-- The shift `η` of Section 3.1: `0 < η ≤ 1` and `η < μ_i` whenever `μ_i > 0`. Then
`λ_i = μ_i - η` is negative iff `μ_i ≤ 0`, and `λ_i ≥ -B`. -/
structure Shift (η : ℝ) : Prop where
  pos : 0 < η
  le_one : η ≤ 1
  lt_mu : ∀ i, 0 < G.mu i → η < G.mu i

/-- `d_0(w) = min_{i : μ_i ≤ 0} w_i` (meaningful when some `μ_i ≤ 0`). -/
def d0 (w : Vec n) : ℝ := ⨅ i : {i : Fin n // G.mu i ≤ 0}, w i.val

/-! ## Chains (Definition 3.3) -/

/-- An `r`-chain in `K` (stages `0, …, m-1`; stage `j` is played at calendar stage `m - 1 - j`). -/
structure Chain (η r : ℝ) where
  m : ℕ
  hm : 0 < m
  w : ℕ → Vec n
  p : ℕ → Vec n
  z : ℕ → Vec n
  hw : ∀ j < m, w j ∈ G.K η
  hp : ∀ j < m, p j ∈ G.E (w j)
  hz : ∀ j < m, ‖z j‖ ≤ r

namespace Chain

variable {G} {η r : ℝ} (C : G.Chain η r)

/-- Translated output `v_j = Y(w_j,p_j) + z_j`. -/
def v (j : ℕ) : Vec n := G.Y (C.w j) (C.p j) + C.z j

/-- Translated continuation `u_j = w_j + z_j`. -/
def u (j : ℕ) : Vec n := C.w j + C.z j

/-- Total hazard `T = ∑_j q(p_j)`. -/
def hazardSum : ℝ := ∑ j ∈ range C.m, hazard (C.p j)

/-- Join error `E = ∑_{j=1}^{m-1} ‖v_{j-1} - u_j‖`. -/
def joinErr : ℝ := ∑ j ∈ Ico 1 C.m, ‖C.v (j - 1) - C.u j‖

end Chain

end Game

/-! ## The dynamic game -/

/-- A strategy profile: `x t j` is the probability that `j` quits at stage `t`. -/
abbrev Profile (n : ℕ) := ℕ → Vec n

/-- All entries lie in `[0,1]`. -/
def IsProfile (x : Profile n) : Prop := ∀ t, IsMixed (x t)

/-- Probability that the game has not ended before stage `t`. -/
def survive (x : Profile n) (t : ℕ) : ℝ := ∏ s ∈ range t, contProb (x s)

/-- Expected payoff of `i` under `x`: `∑_t P(reach t) stagePay + P(never end) c_i`. -/
def Game.payoff (G : Game n) (x : Profile n) (i : Fin n) : ℝ :=
  (∑' t, survive x t * G.stagePay (x t) i) + (⨅ t, survive x t) * G.c i

/-- Player `i` replaces its strategy by the sequence `y`. -/
def deviate (x : Profile n) (i : Fin n) (y : ℕ → ℝ) : Profile n :=
  fun t => Function.update (x t) i (y t)

/-- Nash `ε`-equilibrium: no player gains more than `ε` by any deviation. -/
def Game.IsEpsEq (G : Game n) (x : Profile n) (ε : ℝ) : Prop :=
  IsProfile x ∧ ∀ (i : Fin n) (y : ℕ → ℝ), (∀ t, 0 ≤ y t ∧ y t ≤ 1) →
    G.payoff (deviate x i y) i ≤ G.payoff x i + ε

/-- A degree on `Vec n` (normalization, additivity, homotopy invariance); `Brouwer/Deg.lean`
constructs one, so the main theorem has no degree hypothesis. -/
structure DegreeTheory (n : ℕ) where
  deg : (Vec n → Vec n) → Set (Vec n) → ℝ
  normalization : ∀ (Ω : Set (Vec n)) (y : Vec n), IsOpen Ω → Bornology.IsBounded Ω → y ∈ Ω →
    deg (fun z => z - y) Ω = 1
  additivity : ∀ (f : Vec n → Vec n) (Ω Ω₁ Ω₂ : Set (Vec n)), IsOpen Ω → Bornology.IsBounded Ω →
    ContinuousOn f (closure Ω) → IsOpen Ω₁ → IsOpen Ω₂ → Ω₁ ⊆ Ω → Ω₂ ⊆ Ω → Disjoint Ω₁ Ω₂ →
    (∀ z ∈ closure Ω \ (Ω₁ ∪ Ω₂), f z ≠ 0) → deg f Ω = deg f Ω₁ + deg f Ω₂
  homotopy : ∀ (h : ℝ → Vec n → Vec n) (Ω : Set (Vec n)), IsOpen Ω → Bornology.IsBounded Ω →
    ContinuousOn (fun q : ℝ × Vec n => h q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ closure Ω) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ frontier Ω, h t z ≠ 0) → deg (h 0) Ω = deg (h 1) Ω

/-! ## The equilibrium map (Section 4.1, Lemma 4.1) -/

/-- Projection of `ℝ` onto `[0,1]`. -/
def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

/-- Coordinatewise projection onto `[0,1]^n`. -/
def proj (z : Vec n) : Vec n := fun i => clamp01 (z i)

/-- `Φ_w(z) = π(π(z) + d(w, π(z)))`. -/
def Game.Phi (G : Game n) (w z : Vec n) : Vec n := proj (proj z + fun i => G.gain w (proj z) i)

/-- `f_w = id - Φ_w`; its zeros are exactly the one-shot equilibria. -/
def Game.fmap (G : Game n) (w : Vec n) : Vec n → Vec n := fun z => z - G.Phi w z

/-- `Ω_0 = (-1,2)^n`. -/
def Omega0 (n : ℕ) : Set (Vec n) := Set.univ.pi (fun _ => Set.Ioo (-1 : ℝ) 2)

/-- `S` is open and closed in `E(w)`. -/
def Game.IsolatedIn (G : Game n) (w : Vec n) (S : Set (Vec n)) : Prop :=
  S ⊆ G.E w ∧ IsClosed S ∧ IsClosed (G.E w \ S)

/-- The open set `O ⊆ Ω_0` isolates `S` in `E(w)`: `S ⊆ O` and `closure O ∩ E(w) = S`. -/
def Game.Isolates (G : Game n) (w : Vec n) (S O : Set (Vec n)) : Prop :=
  IsOpen O ∧ O ⊆ Omega0 n ∧ S ⊆ O ∧ closure O ∩ G.E w = S

open Classical in
/-- The index of a set `S` of one-shot equilibria (meaningful when `S` is isolated). -/
def Game.ind (G : Game n) (D : DegreeTheory n) (w : Vec n) (S : Set (Vec n)) : ℝ :=
  if h : ∃ O, G.Isolates w S O then D.deg (G.fmap w) h.choose else 0

/-- A function that is locally constant on a preconnected set is constant on it. -/
lemma _root_.IsPreconnected.eq_of_locallyConst {X Y : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {f : X → Y} (hloc : ∀ x ∈ S, ∀ᶠ y in nhdsWithin x S, f y = f x)
    {a b : X} (ha : a ∈ S) (hb : b ∈ S) : f a = f b := by
  let : TopologicalSpace Y := ⊥
  have : DiscreteTopology Y := ⟨rfl⟩
  refine hS.constant (fun x hx => ?_) ha hb
  rw [ContinuousWithinAt, nhds_discrete Y, Filter.tendsto_pure]
  exact hloc x hx

end QG

