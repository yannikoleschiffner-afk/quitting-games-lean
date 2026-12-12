# Supplementary material

For the paper **Existence of ε-equilibria in quitting games with any number of players**.
Paper: SSRN preprint 7807698 (https://ssrn.com/abstract=7807698). Archived release: https://doi.org/10.5281/zenodo.25012846.
Code license: Apache-2.0.

## Contents

| Path | What it is |
|---|---|
| `lean/` | Lean 4 + Mathlib formalization. `QG.main` states that every quitting game with n ≥ 2 players has a Nash ε-equilibrium for every ε > 0, with no further hypothesis. `lean/README.md` maps the modules to the paper. |
| `StatementAudit.lean` | Prints the statement of `QG.main`, every definition it uses and its axioms; evaluates the payoff on simple profiles; proves that "never quit" is not a 1/2-equilibrium of a two-player game. |
| `sv_example_check.py` | Exact-arithmetic check of the paper's remark on the example of Solan and Vieille, including the quartic for their period-2 equilibrium. |

## Lean

Requires [elan](https://github.com/leanprover/elan), the Lean toolchain manager. The toolchain is fixed in
`lean/lean-toolchain` (`leanprover/lean4:v4.37.0-rc2`) and the Mathlib commit in `lean/lake-manifest.json`.

```
cd lean
lake exe cache get                     # Mathlib's build cache (network access, several GB)
lake build                             # a few minutes once the cache is present
lake env lean ../StatementAudit.lean   # the statement, its definitions and its axioms
```

`QG.main` depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Example

Requires Python 3 with sympy and python-flint (tested with Python 3.12, sympy 1.14 and python-flint 0.9).

```
python sv_example_check.py             # a few seconds; the last line is ALL CHECKS PASSED
```

## Scope of the formalization

Not formalized: the case n = 1, which is trivial; the reduction from mixed to behavior strategies (in Lean, a
deviation is any sequence of quitting probabilities; the reduction is the short argument in Section 2 of the
paper); and the remarks on the example and on uniformity. The example is checked by `sv_example_check.py`.
