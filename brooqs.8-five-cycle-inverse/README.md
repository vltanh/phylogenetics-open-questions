# `brooqs.8`: exact five-component F inversion

**Status: Partial for the catalogue question. Claimed complete for every positive five-component cycle.**

The BROOQS paper asks for inheritance and branch-length recovery from its compressed F-matrix.
This package gives an exact inverse for all four numerical parameters visible to its distinct-component
quartet law: inheritance probability and the three nonhybrid cycle-edge survivals. It also gives the
complete stochastic image and recovers the circular order and hybrid component without a spectral
conjecture. Components can contain arbitrarily many taxa.

## Main result

For order `0,1,2,3,4`, hybrid component `0`, nonhybrid path survivals `x,y,z` and inheritance `g` toward
parent `1`, let `Δij = F[i,j+1]+F[i+1,j]-F[i,j]-F[i+1,j+1]` (indices modulo five). Put
`A=Δ02, B=Δ03, C=Δ14, D=Δ24, E=Δ13`, and `S=A+D, T=B+C`.

- The four informative contrasts are positive and `E=0`.
- `y` is the unique positive root of `4y²+(8+S-T)y+3S+T-12=0`.
- `g=(D/(1-y)+C/(y+3))/4`, `x=1-C/(g(y+3))`, and `z=1-B/((1-g)(y+3))`.
- Exact stochastic membership is equivalent to symmetry, diagonal zero, row sums four, `E=0`,
  `A,B,C,D>0`, `3S+T<12`, `D(y+3)>3C(1-y)`, and `A(y+3)>3B(1-y)`.
- Of the twelve cyclic orders modulo reversal/rotation, exactly one has all five contrasts
  nonnegative. Eleven explicit negative certificates exclude the others; the unique zero identifies
  the hybrid component.
- The inverse for `y` and `w=gx+(1-g)z` is globally one-half Lipschitz in the maximum error of `(S,T)`.

This is a quadratic-algebraic inverse, with no exceptional locus inside `0<g,x,y,z<1`.
Hybrid incoming lengths and component attachments are absent from this data summary and are not inferred.

## Prior work and scope

Full-CF numerical identifiability is already known from Allman–Baños–Garrote-Lopez–Rhodes (2024),
Propositions 22 and24, DOI [10.1007/s11538-024-01339-4](https://doi.org/10.1007/s11538-024-01339-4).
This package addresses the compressed F statistic and explicitly credits that prior result.
The source BROOQS paper leaves parameter recovery from F open:
[10.64898/2026.08.31.748319](https://doi.org/10.64898/2026.08.31.748319).
The audit of 402 remote refs found no previous original BROOQS attempt. See [RESEARCH.md](RESEARCH.md).

Larger cycles and statistical fitting to noisy matrices remain open here. Selecting a five-row
submatrix from a larger F matrix does not remove its extra quartet contributions. The exact calculator
rejects noisy data outside the exact image; it is not presented as a production statistical estimator.
This does not settle BROOQS-Spectral consistency.

## Run the exact calculator and checks

```bash
python -m pip install -r checks/requirements.txt
python checks/five_cycle.py examples/five_cycle.json
python checks/verify.py
python lean/scripts/sync_palomar.py --check
python checks/check_package.py
```

The CLI uses exact rational and quadratic-algebraic arithmetic; decimal output is only a display.
The fixture recovers `(g,x,y,z)=(2/5,1/3,2/3,3/4)` up to the deterministic parental convention.
Checks cover the symbolic CF bridge, 625 rational round trips, 7,500 order comparisons, 625 stability
comparisons, 81 radical image inversions, twelve fully relabelled recoveries, and all eleven certificates.

## Deliverables and proof status

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- `lean/FiveCycle`: explicit definitions and complete source proof drafts for all six numbered results.
- `lean/palomar/FiveCycle`: independent Challenge, Solution, comparator configuration and official v0.4 metadata.
- [SUBMISSION.md](SUBMISSION.md): pinned reproducibility and Palomar handoff instructions.

The 25 targets and copied definitions are literally synchronized. Implementation/Solution files contain
no intentional admissions or custom axioms. Independent agents reviewed the mathematics and proof source.
**Lean compilation, kernel verification, Comparator, NanoDa, human expert review, and external Palomar
submission have not been performed.** The package is ready for that validation/submission workflow;
source review is not represented as successful formal checking.

BROOQS already establishes order and hybrid-component recovery from F in its stated regime.
The finite order/zero certificates here are credited specializations supporting the numerical inverse,
not a claim of new general topological identifiability.


## November 30 extension: all positive six-component cycles

The accompanying [six-cycle research addendum](docs/six_cycle_addendum.md) proves **global identifiability from six compressed F contrasts** when the cycle order and hybrid component are known. The entire open stochastic six-component domain is covered: inheritance and four nonhybrid path-edge survivals are recovered using a quadratic with at most two candidates, followed by complementary-inheritance and exact full-matrix tests. See [CONTINUATION.md](CONTINUATION.md) for scope and reproducibility.

This adds a second, separate 14-target source-reviewed Lean/Palomar draft in `lean/SixCycle/` and `lean/palomar/SixCycle/`, while retaining the five-component package. Together the question directory contains **39** Palomar targets; neither Lean module has been compiled. The six-cycle result does **not** settle arbitrary cycle size, unknown-order statistical estimation, or the BROOQS-Spectral conjecture.

## All-size extension: every positive d-cycle, d ≥ 5

**November 30:** A further [general-cycle paper](docs/general_cycle.md) gives a complete exact inverse for all **d ≥ 7** with known cyclic orientation and hybrid component. Together with the five-/six-component papers, this gives population recovery of all **observable** positive cycle parameters for every d ≥ 5. The d ≥ 8 inverse is **rational**, and the d = 7 inverse uses one uniquely selected stochastic quadratic root. All middle edges are recovered from selected interior cyclic differences, and a positive coefficient of F[0,1] recovers inheritance and both endpoint edges.

The [general solver](code/general_cycle.py) checks the full matrix using exact quartet enumeration; [independent reconstruction checks](checks/verify_general_cycles.py) cover d=7...20, and [quartet case-table checks](checks/verify_aggregation.py) cover both parental trees. The paper also proves strong consistency of a plug-in estimator from independent complete gene trees with potentially dependent quartets within each locus.

A third Palomar package in `lean/palomar/GeneralCycle/` adds **14 algebraic proof-draft targets**, making **53** across the three scoped inverses (25+14+14). The universal quartet-counting lemma and statistical Hoeffding corollary are hand-proved but **not kernel formalized**; all Lean sources are uncompiled drafts. This remains **Partial for the original broader inference problem**, including unknown order, gene-tree errors, missing data and structurally unobservable hybrid-edge lengths. The BROOQS-Spectral conjecture is not assumed or settled.
