# Exact stochastic coordinates for an internal phylogenetic three-cycle

This directory gives an exact stochastic-image and fibre description for the
seven-parameter map in Allman, Baños, Garrote-Lopez and Rhodes (2024), Proposition
36(a). It addresses the fully sampled internal-three-cycle case of catalogue
question `allman2024.1` and advances the constrained-search question
`allman2024.3`.

The authors already give an algebraic inverse with one free parameter. The
remaining problem is deciding which inverse values are stochastic. Fixing a
biological edge parameter can lose attainable quartet concordance factors.
Here the optimization coordinates are the six observable values themselves,
and admissibility is an exact scalar feasibility test. Every stochastic
parameter in the fibre can be recovered.

## Result

Write `(a,b,c,d,e,f) = 3(α,β,η,δ,ε,ζ)` for the six repeated CF coordinates
of the source model and put `D = cd − f`. The basic conditions are

`0 < c,d < 1`, `f > 0`, `D > 0`.

Set

```text
U = cr + D                         V = d + r
P = (a − bc)rV + (e − bd)U
H1 = (2bU − ar)V² − 2eUV + efr
H2 = (2bV − e)U² − 2aUVr + afr²
```

The coordinates arise from stochastic parameters **if and only if** there is
an `r` in the open interval `(D/(1−c), 1−d)` satisfying

```text
P > 0             rD − P > 0
H1 > 0            rPU − DH1 ≥ 0
H2 > 0            PVD − rH2 ≥ 0.
```

These six polynomials have degree at most four. Their real roots partition the
bounded interval into finitely many sign cells. Root points must also be checked:
the source model allows zero-length hybrid edges, and an admissible certificate
can be isolated.

With `W = UV − fr`, recovery is

```text
g  = Ur/W             x  = fr/(UV)
l1 = P/(rD)           l2 = U/r           l3 = V
h1 = DH1/(rPU)        h2 = rH2/(PVD).
```

Every recovery denominator is positive on the feasible domain. The recovered
parameters produce exactly the original six coordinates. Conversely, every
stochastic parameter tuple is recovered with `r = l3 − d`; different feasible
values of `r` give different parameter tuples. Thus a CF-based objective has
exactly the same attainable values on the six-coordinate domain as on the
original seven-parameter domain.

## Scope

The parameter domain is

`0 < g,x,l1,l2,l3 < 1`, `0 < h1,h2 ≤ 1`.

This is the source model with positive finite tree-edge lengths, nonnegative
finite hybrid-edge lengths, and both parental inheritance probabilities
positive. The theorem has no additional genericity assumption. It does not
cover collapsed tree edges, infinite lengths, or zero inheritance. The formal
model is the published polynomial map: the graph-valued network multispecies
coalescent process is not independently formalized here.

The local stochastic-image problem is settled for this map. A complete
full-network inference algorithm, compatibility between multiple fitted local
blocks, cases with fewer sampled descendants, and empirical optimizer
performance remain outside this result. No new statistical accuracy guarantee
is claimed.

## Paper and proof correspondence

The draft is [docs/paper.pdf](docs/paper.pdf), with source
[docs/paper.tex](docs/paper.tex).

| Paper result | Lean declarations |
| --- | --- |
| Theorem 2.1: exact image | `stochastic_image` |
| Theorem 2.1: stochastic witness and forward round trip | `recover_stochastic`, `observe_recover` |
| Theorem 2.1: every parameter in every fibre | `recover_observe`, `fibre_characterization`, `recover_injective` |
| Theorem 2.2: six sign tests on a bounded interval | `feasible_signs`, `feasible_interval` |
| Corollary 2.3: attainable objective values | `objective_values` |
| Proposition 3.1: polynomial certificates | `Algebra.lean` |
| Proposition 3.2: a feasible fibre need not be an interval | `noninterval_example` |

The independent Palomar Challenge contains the definitions copied verbatim from
`Defs.lean`. The Solution proves the same eight statements without importing the
Challenge. Only the Challenge has proof placeholders. The code contains no
additional proof axioms.

## Exact reference solver

`checks/recover.py` implements exact rational-input feasibility and parameter
recovery using SymPy's real-root isolation. `checks/test_recover.py` checks
forward/inverse identities, feasible cells, weak-boundary cases and candidate
hybrid orientations. The Python implementation and SymPy are outside the
Lean-kernel assurance boundary; the image and sign equivalence on which they
operate are the formal theorems.

With Python 3.10 or later, install the pinned dependency and run an exact example:

```sh
python3 -m pip install -r checks/requirements.txt
python3 checks/recover.py --parameters 1/3 1/2 2/3 3/4 4/5 1 1 --orientations
```

This constructs the six coordinates from the supplied parameters and checks the
three candidate hybrid-cherry placements in the specified central-three-cycle
model. For direct data input, use `--coordinates a b c d e f`; integer fractions
and decimal literals are interpreted as exact rational numbers.

## Reproduction

Lean and Mathlib are pinned to `v4.37.0-rc1`. The Python reference checks require
SymPy 1.14.0, pinned in `checks/requirements.txt`.

Verification on 2026-11-29: native Lean compiled all five proof-library modules,
the independent Challenge, and the Solution successfully. The axiom audit checked
17 declarations, including `noninterval_example`; every declaration uses exactly
`propext`, `Classical.choice`, and `Quot.sound`. The fresh definition-copy and
eight-statement comparison passed. The six-page PDF was rendered and visually
checked. Comparator/NanoDa validation was not completed in this environment:
the required bubblewrap sandbox could not create its `NETLINK_ROUTE` socket
(`Operation not permitted`).

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/check_statements.py
lake env lake comparator --config=palomar/TriangleCoordinates/comparator.json
cd ..
python3 checks/test_recover.py
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Comparator requires its supported sandbox environment. A Palomar submission
uses `allman2024.1-stochastic-triangle-coordinates/lean` as the project path.
The metadata and theorem list are in
`lean/palomar/TriangleCoordinates/formalization.yaml` and `comparator.json`.

## Source and credits

Allman, E. S., Baños, H., Garrote-Lopez, M. and Rhodes, J. A. (2024).
*Identifiability of Level-1 Species Networks from Gene Tree Quartets*.
Bulletin of Mathematical Biology 86, 110.
[doi:10.1007/s11538-024-01339-4](https://doi.org/10.1007/s11538-024-01339-4).

The source's Proposition 36(a) provides the forward map; Proposition 36(c)
provides the prior algebraic inverse. Section 6 states the stochastic
parameter-reduction question.

The-Anh Vu-Le directed the project. OpenAI Codex derived the chart, wrote the
proofs and draft, and implemented the reference solver. No source-author
endorsement or external mathematical review is claimed. Apache-2.0, as in the
repository license.
