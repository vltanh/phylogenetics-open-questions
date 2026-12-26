# Exact fibres for five-taxon binary phylogenies after informative-character filtering

**Question:** [`allman2010.3`](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv), from Appendix D of
[Allman, Holder and Rhodes (2010)](https://doi.org/10.1016/j.jtbi.2009.12.001).

**Scope:** a partial answer to the original question, with a complete classification on
the simultaneous equal-cherry locus. The exactly-one-equal-cherry case remains open
in this package.

The original paper proves generic numerical identifiability for the five-taxon binary
symmetric model conditioned on parsimony-informative characters. It leaves open the
exceptional cases where the two pendant transition matrices in a cherry are equal.
This draft proves nonidentifiability at **every strict-interior parameter point with
both cherry equalities**. It describes the entire fibre in the full seven-edge,
positive-fidelity model, including competitors not assumed symmetric in advance.

## Result

The known tree has cherries `{1,2}` and `{4,5}` and central leaf `3`. Its pendant
fidelities are `(a,b,c,d,e)` and its internal fidelities are `(u,v)`, all strictly
between zero and one. On the locus `a=b=x`, `d=e=y`, define

\[
X=x^2,\quad Y=y^2,\quad A=xuc,\quad B=yvc,\quad C=xyuv.
\]

These coordinates describe actual interior models exactly when

\[
0<X,Y<1,\quad A,B,C>0,\quad AB<C,\quad AC<XB,\quad BC<YA.
\]

Four ratios `(R,S,D,H)` of informative pattern probabilities determine a rational
curve. Writing `w=(D+Rt)/S`, its points are

\[
\left(
\frac{t-1}{t+1},\frac{w-1}{w+1},\frac{t-S}{t+1},
\frac{w-R}{w+1},\frac{tw-H}{(t+1)(w+1)}
\right).
\]

Every admissible point with `t,w>1` gives exactly the same full labelled conditional
distribution. Every interior parameter vector giving that distribution occurs on this
curve. There is an open interval of admissible `t` around every original parameter
point, and the parametrization is injective. Thus the failure is uniform across an
infinite physical family, with no zero-length or saturated edge required.

The formalization starts with the transition probability `(1±q)/2` and sums over all
eight assignments to the hidden states. It proves the probability table, the exact
coordinate domain and inverse realization, the forcing of cherry symmetry by the
observations, and the open-interval argument. The probability table is not an assumed
model definition.

## Exact example

These distinct vectors are all in the strict physical interior:

| Model | `a=b=d=e` | `c` | `u=v` |
| --- | ---: | ---: | ---: |
| A | `2/5` | `1/2` | `1/5` |
| B | `1/2` | `2/5` | `5/7` |

They have identical conditional probabilities for all 20 labelled informative
patterns. Both have `(R,S,D,H)=(9/7,9/7,0,275/147)`. Their unfiltered `14` pattern
probabilities are different: `441/20000` and `9/512`. Filtering has removed information
that distinguishes the unfiltered models.

## Files and verification

- [Verification record](checks/verification-status.md): normal library build,
  216-declaration axiom audit, and all six Palomar statements accepted by
  Lean, NanoDa and con-ron in remote CI.
- [Manuscript source](docs/paper.tex) and [paper](docs/paper.pdf).
- [Model definitions](lean/FilteredFibres/Defs.lean),
  [pruning identities](lean/FilteredFibres/Pruning.lean),
  [coordinate realization](lean/FilteredFibres/Coordinates.lean),
  [rational algebra](lean/FilteredFibres/Algebra.lean),
  [observational equivalence](lean/FilteredFibres/Observations.lean),
  [main theorems](lean/FilteredFibres/Main.lean), and
  [exact example](lean/FilteredFibres/Example.lean).
- [Palomar Challenge](lean/palomar/FilteredFibres/Challenge.lean),
  [Solution](lean/palomar/FilteredFibres/Solution.lean),
  [comparator configuration](lean/palomar/FilteredFibres/comparator.json), and
  [registry metadata](lean/palomar/FilteredFibres/formalization.yaml).

Lean and Mathlib are pinned to `v4.37.0-rc1`. To reproduce:

```sh
cd lean
lake exe cache get
LEAN_NUM_THREADS=1 lake build FilteredFibres Palomar
lake env lean -j1 scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
bash scripts/verify-comparator.sh
cd ..
python3 checks/verify.py
```

`checks/diagnose_lean.py` is a failure-triage utility: it temporarily concatenates
proof modules to collect downstream elaboration errors. It creates no library
artifacts and does not replace any verification command above.

The independent Python checks use only the standard library and exact rational
arithmetic. They check 243 interior parameter vectors against a direct hidden-state
sum, all ten minority-pair classes and complements, rational fibre perturbations,
and the full twenty-pattern equality in the example. These are diagnostics; the
universal results are established by the Lean proofs.

Only the standalone Challenge contains `sorry`. The Solution and mathematical library
must pass the axiom audit with only `propext`, `Classical.choice` and `Quot.sound`.
The submission project path is `allman2010.3-filtered-five-taxon-fibres/lean`.

## What remains open

The original question includes the locus with exactly one equal cherry. This package
does not settle it. It also does not assert nonidentifiability after imposing a
molecular-clock constraint on both the original and competing models. Topology
identifiability, larger numbers of taxa and more than two states are outside its scope.

## Credits

The-Anh Vu-Le directed the research. OpenAI Codex derived the result and wrote the
formalization, manuscript and checks. No human review is asserted. Apache-2.0, as in
the parent repository.
