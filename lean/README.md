# QuittingGames: Lean 4 formalization of the existence theorem

This is a formal proof, in Lean 4 with Mathlib, that every quitting game with n ≥ 2 players has a Nash ε-equilibrium
for every ε > 0. The theorem has no hypotheses beyond `2 ≤ n` and `0 < ε`; the topological degree the proof uses is
constructed in `QuittingGames/Brouwer/`. The development follows the paper.

```lean
theorem QG.main {n : ℕ} (G : QG.Game n) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : QG.Profile n, G.IsEpsEq x ε
```

`#print axioms QG.main` reports `[propext, Classical.choice, Quot.sound]`: no `sorry`, and no axiom of our own.

## Definitions (Basic.lean)

| name | definition |
|---|---|
| `Game n` | `r : Finset (Fin n) → Fin n → ℝ` (payoff if exactly S quits) and `c : Fin n → ℝ` (payoff if nobody ever quits) |
| `Profile n` | `ℕ → Fin n → ℝ`: `x t j` is the probability that j quits at stage t, given that the game is still running |
| `Game.payoff` | `∑' t, survive x t * stagePay (x t) i + (⨅ t, survive x t) * c i` |
| `Game.IsEpsEq` | `x` takes values in [0,1], and no player gains more than ε by replacing its own sequence by any sequence `y : ℕ → [0,1]` |

- Deviations by sequences cover all deviations: nothing is observed before absorption, so a mixed strategy is an
  average of pure quitting dates.
- `../StatementAudit.lean` prints these definitions and checks that they are not vacuous:
  - `payoff` takes the right values on simple profiles;
  - "never quit" is not a 1/2-equilibrium of a simple two-player game.

## The degree (Brouwer/)

The proof uses a function `deg f Ω` with three properties, for admissible data (Ω open and bounded, f continuous on
the closure of Ω): normalization, additivity/excision, and homotopy invariance. Their exact statements are the fields
of the structure `DegreeTheory n` in `Basic.lean`. Mathlib has no degree theory, so `Brouwer/` builds a real-valued one
from scratch:

- `Core.lean` defines Heinz's integral `J F Ω = ∫_Ω φ(F x) det DF(x) dx`, with a fixed smooth bump φ of integral 1
  that vanishes for ‖y‖ ≥ 1/2. It proves smooth homotopy invariance (`J_homotopy`):
  - the pullback β = H*(φ·vol) of an n-form along a smooth homotopy is closed, because dβ = H*(dω) and dω is an
    (n+1)-form on ℝⁿ, hence 0;
  - evaluating dβ = 0 on (∂_t, ∂_1, …, ∂_n) and integrating by parts in x shows that t ↦ J(H_t) is constant.
- `Approx.lean`: continuous maps on compact sets have smooth uniform approximations.
- `Deg.lean`:
  - `dsm g Ω = J(c·g, Ω)` for smooth g and any scale c > 0 with ‖c·g‖ ≥ 1 on ∂Ω;
  - `deg f Ω = dsm g Ω` for any smooth g with ‖g − f‖ < ‖f‖ on ∂Ω;
  - proofs of the three properties.

`Main.lean` packages this as `brouwerDegree n : DegreeTheory n`. The proof never uses integer values: it compares
degrees only through the three properties and through the fact that a locally constant function on a connected set
is constant.

## Modules

| module | content (paper reference) |
|---|---|
| `Basic.lean` | definitions, the box `K` with lower bounds `μ_i - η`, the shift `Shift η`, chains (Def. 3.3), the interface `DegreeTheory`, equilibrium map Φ_w, index `ind` |
| `Interfaces.lean` | the facts each module proves, as structures |
| `OneShot.lean` | one-shot facts: thresholds (Lemma 3.1), box for any lower bound `≤ μ` (Lemma 3.2), rival hazards (Lemma 3.4), hazard of nontrivial equilibria (Lemma 4.2), the solo stage (Lemma 4.3) |
| `Payoff.lean` | normalization, backward induction and regret (Lemmas 3.5–3.6, Cor. 3.7; the same `η` is the slack of the end block), cases (ii) and (iii) of Thm 5.5 |
| `Potential.lean` | the smooth potential (Prop. 3.8) |
| `Degree.lean` | index facts (Lemma 4.1) |
| `LocalIndex.lean` | solo inequality (Lemma 4.3), no local minimizer of `V` on `K` in `F = D0` (Lemma 4.4) |
| `Collar.lean` | boundary collar (Lemma 5.1, Appendix A), with `λ_i = μ_i - η` in place of `μ_i` |
| `Topology.lean` | sublevel components, selected degree (Lemma 4.5), first bad level, nontrivial selected degree (Lemmas 5.2, 5.3, Prop. 5.4) |
| `Brouwer/Core.lean`, `Brouwer/Approx.lean`, `Brouwer/Deg.lean` | the degree (see above) |
| `Main.lean` | `brouwerDegree`, the choice of `η`, Theorem 5.5 and the Main Theorem |

The formalization uses the cruder bound `B = 1 + ∑_{S ⊆ I} ∑_i |r_i(S)| + ∑_i |c_i|` in place of the paper's maximum
(the structure `Game` also has an entry `r ∅`, which is never used but is included in the sum).

The shift `η` (Section 3.1): `0 < η ≤ 1` and `η < μ_i` whenever `μ_i > 0` (`Game.Shift η`). The box is
`K η = ∏_i [μ_i - η, B]`, the same `η` is the slack of the end block in the regret estimate, and `Main.lean`
picks `η = min {ε/16, 1, half of the smallest positive μ_i}`. Lemma 4.4 replaces the older local-index argument:
the proof is a first-order condition on the box, compared with the solo inequality (`Game.noLocalMin`). The file
`LocalIndex.lean` keeps its old name.

Size (`wc -l`): 4,092 lines. The game-theoretic part has 3,488 lines (Basic 234, Interfaces 115, OneShot 664,
Payoff 612, Potential 204, Degree 327, LocalIndex 167, Collar 470, Topology 592, Main 103); the degree construction
has 602 (Core 308, Approx 61, Deg 233). `QuittingGames.lean` has 2.

## Build

```
lake exe cache get   # Mathlib cache
lake build
lake env lean ../StatementAudit.lean   # prints the statement, its definitions and its axioms
```

Toolchain: `leanprover/lean4:v4.37.0-rc2`. Mathlib is pinned in `lake-manifest.json`. The only build warnings are
Lake's notes that Mathlib is designed for the module system. The exact check of the paper's example is `../sv_example_check.py`.
