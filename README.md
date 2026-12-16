<!-- header:start: banner and badges are generated; edit the generator, not this block -->
<p>
<picture>
  <source media="(prefers-color-scheme: dark)" srcset=".github/assets/banner-dark.svg">
  <img alt="Existence of ε-equilibria in quitting games with any number of players. The main theorem, for every n ≥ 2 and ε &gt; 0, is formally verified in Lean 4. Hasse diagram of the 15 quitting sets of the four-player example of Solan and Vieille (2002), joined by their 28 inclusions; the six sets marked in colour are those that can end play in the period-2 equilibrium checked by sv_example_check.py, where only players 1 and 3 quit in odd stages and only players 2 and 4 in even stages." src=".github/assets/banner-light.svg" width="100%">
</picture>
</p>

<p>
<a href="https://doi.org/10.5281/zenodo.25012846"><img alt="DOI 10.5281/zenodo.25012846" src="https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25012846-a3341f?style=flat-square&labelColor=1c1b19"></a>
<img alt="Lean v4.37.0-rc2" src="https://img.shields.io/badge/Lean-v4.37.0--rc2-4b4842?style=flat-square&labelColor=1c1b19">
<a href="LICENSE"><img alt="Licence: Apache-2.0" src="https://img.shields.io/badge/licence-Apache--2.0-4b4842?style=flat-square&labelColor=1c1b19"></a>
</p>
<!-- CI badge, off until .github/workflows/lean.yml has had a green run on GitHub; then show it (at most three badges in the row):
<a href="https://github.com/yannikoleschiffner-afk/quitting-games-lean/actions/workflows/lean.yml"><img alt="check: lean.yml" src="https://img.shields.io/github/actions/workflow/status/yannikoleschiffner-afk/quitting-games-lean/lean.yml?style=flat-square&labelColor=1c1b19&label=check"></a>
-->
<!-- header:end -->

Supplementary material for the paper of this title by Yannik Ole Schiffner (preprint, under review at a journal). Archived on Zenodo: the code here is [version 1.1](https://doi.org/10.5281/zenodo.25285092),
and the paper refers to [version 1](https://doi.org/10.5281/zenodo.25012846); see [Changes since version 1](#changes-since-version-1).
Code license: Apache-2.0.

The paper proves that every quitting game with finitely many players has, for every ε > 0, a Nash ε-equilibrium.
Solan and Vieille (2002, p. 365) wrote that it was not known whether this holds. For two or more players the theorem
is proved in Lean 4 with Mathlib:

```lean
theorem QG.main {n : ℕ} (G : QG.Game n) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : QG.Profile n, G.IsEpsEq x ε
```

`#print axioms QG.main` reports `[propext, Classical.choice, Quot.sound]`, Lean's three standard axioms: the proof
has no `sorry` and adds no axiom.

## How the proof is organised

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/figures/architecture-dark.svg">
  <img alt="Import graph of the Lean files. Basic and Interfaces at the top lead to seven proof modules (OneShot, Payoff, Potential, Degree, LocalIndex, Collar, Topology), which all feed Main, the file that proves QG.main. The degree construction Brouwer/ (Core, Approx, Deg) imports only Mathlib and also feeds Main." src="docs/figures/architecture-light.svg">
</picture>

Each box is a file of `lean/QuittingGames/` with its length and, for the proof modules, the results of the paper it
proves; an arrow from A to B means that B imports A. `Basic.lean` holds every definition the statement of `QG.main`
uses, `Interfaces.lean` states as structures the facts that the other modules prove, and `Main.lean` combines them
into Theorem 5.5 and the Main Theorem. The topological degree is built separately in `Brouwer/` (3 files, 602
lines), which imports only Mathlib. In all, the formalization has 4,088 lines in 14 files: 3,484 in the 10
game-theoretic files, 602 in `Brouwer/` and 2 in the root file `QuittingGames.lean`.

Section, lemma, theorem and equation numbers in the Lean files refer to the paper. The figure is drawn from the import
lines and line counts by `python docs/make_architecture.py`.

## Contents

| Path | What it is |
|---|---|
| `lean/` | Lean 4 + Mathlib formalization. `QG.main` states that every quitting game with n ≥ 2 players has a Nash ε-equilibrium for every ε > 0, with no further hypothesis. [`lean/README.md`](lean/README.md) maps the modules to the paper. |
| `StatementAudit.lean` | Prints the statement of `QG.main`, every definition it uses and its axioms; evaluates the payoff on simple profiles; proves that "never quit" is not a 1/2-equilibrium of a two-player game. |
| `sv_example_check.py` | Check of the paper's remark on the example of Solan and Vieille, including the quartic for their period-2 equilibrium, in exact arithmetic (sympy) and with rigorous interval bounds (python-flint). |
| `docs/` | The figure above (`figures/`, light and dark variants) and `make_architecture.py`, which draws it. |

## Changes since version 1

On Zenodo, version 1 is commit [94974de](https://github.com/yannikoleschiffner-afk/quitting-games-lean/tree/94974de) and
version 1.1 has the code of commit [10ab6e1](https://github.com/yannikoleschiffner-afk/quitting-games-lean/tree/10ab6e1). The statement of `QG.main`, the
definitions it uses, `StatementAudit.lean` and `sv_example_check.py` have not changed since then. In the library one
unused lemma and one unused hypothesis were removed, the lemma `eq_of_locallyConst` moved into the namespace `QG`, and
some comments now use the terms and numbers of the paper instead of those of an earlier draft.

## Lean

Requires [elan](https://github.com/leanprover/elan), the Lean toolchain manager. The toolchain is fixed in
`lean/lean-toolchain` (`leanprover/lean4:v4.37.0-rc2`) and the Mathlib commit in `lean/lake-manifest.json`.

```sh
cd lean
lake exe cache get                     # Mathlib's build cache (network access, several GB)
lake build                             # a few minutes once the cache is present
lake env lean ../StatementAudit.lean   # the statement, its definitions and its axioms
```

The workflow [`.github/workflows/lean.yml`](.github/workflows/lean.yml) runs these three steps on every push and pull
request to `main` and fails unless `QG.main` depends only on `propext`, `Classical.choice` and `Quot.sound`. It also runs
`sv_example_check.py`.

## Example

Requires Python 3 with sympy and python-flint (tested with Python 3.12, sympy 1.14 and python-flint 0.9).

```sh
python sv_example_check.py             # a few seconds; the last line is ALL CHECKS PASSED
```

## Scope of the formalization

Not formalized: the case n = 1, which is trivial; the reduction from mixed to behavior strategies (in Lean, a
deviation is any sequence of quitting probabilities; the reduction is the short argument in Section 2 of the
paper); and the remarks on the example and on uniformity. The example is checked by `sv_example_check.py`.

## Cite

[`CITATION.cff`](CITATION.cff) holds the citation data, and GitHub shows it under "Cite this repository". Please cite
the paper and, for the code, the archived version you used: 1.1 (https://doi.org/10.5281/zenodo.25285092) or
1 (https://doi.org/10.5281/zenodo.25012846).

## Related

[uniform-equilibrium-lean](https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean): the Lean
formalization for *Uniform equilibrium in finite stochastic games* (https://doi.org/10.5281/zenodo.25130585). It
contains a copy of the degree construction in `Brouwer/`.

## References

- E. Solan and N. Vieille, Quitting games, *Mathematics of Operations Research* 26 (2001), 265–285.
- E. Solan and N. Vieille, Quitting games – an example, *International Journal of Game Theory* 31 (2002), 365–381.
