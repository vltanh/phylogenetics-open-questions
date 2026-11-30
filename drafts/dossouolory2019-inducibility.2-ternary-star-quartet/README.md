# Exact ternary inducibility of the star quartet

**Question:** `dossouolory2019-inducibility.2`  
**Mathematical status:** **Claimed**  
**Formal status:** The pinned Lean build and axiom audit passed for all 19 targets.

For the rooted four-leaf tree $Q_4$ whose root branches are a three-leaf star and a leaf,

\[
I_3(Q_4)=\frac{59}{416}\approx0.1418269231.
\]

The package claims the sharper finite theorem

\[
c(Q_4,T)\le \frac{59N^4}{9984}-\frac{N^2}{24}+\frac N{26}
\qquad(N=|T|)
\]

for every ternary topological tree. Equality is characterized by actual recursive centre moves: the tree must admit a centre with four identical complete ternary branches of height $h$, so $N=4\cdot3^h$. Every such size is attained. The bound need not be attained at other leaf counts.

## Contribution and prior work

Dossou-Olory and Wagner's [2019 paper](https://doi.org/10.23638/DMTCS-21-4-13) already supplied the lower bound $59/416$, the consecutive-height complete-ternary construction, and the coupled counting recurrences. Their upper bound was $73848853/514606225\approx0.143506$.

The new claim is a sharp upper bound, its finite equality characterization, and a quantitative quartic certificate. The proof bounds branches at a leaf centroid, whose existence is proved by terminating local moves. It therefore applies to every finite ternary topological tree, rather than only a restricted construction family.

Repository/history/branch/PR and primary-literature searches found no prior attempt at this exact repository question and no later exact answer. The existing binary $A_5$ project uses $Q$ for a different quartet. See the [audit and proof ledger](docs/RESEARCH.md), including access limitations. This is a bounded novelty audit, not a priority guarantee.

## Deliverables

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Lean development](lean/QFour), with the same recursive allocation model and theorem statements as the paper.
- [Independent Challenge](lean/palomar/QFour/Challenge.lean), [Solution](lean/palomar/QFour/Solution.lean), [Comparator configuration](lean/palomar/QFour/comparator.json), and [formalization metadata](lean/palomar/QFour/formalization.yaml).
- [Submission instructions](SUBMISSION.md), reproducible `submission.zip`, and SHA-256 manifests.
- [Validation record](docs/VERIFICATION.md), [independent finite checker](checks/check_route.py), and [saved results](checks/route_checks.json).

## What the formal draft proves

The concrete type has leaf, binary, and ternary constructors. Its primitive star and quartet counts enumerate the disjoint leaf allocations described in the paper. The source proves branch domination and equality, centre invariance and constructive centroid existence, the homogeneous quartic and equality case, the global finite theorem, the complete equality class, and the greatest limit of ordinary four-leaf densities.

The paper explains the bijection between these allocations and ordinary induced leaf subsets. A separate arbitrary-graph isomorphism quotient is outside the formal scope. No theorem assumes centroid existence or the target bound.

Nineteen independent Challenge targets exactly match Solution signatures. Library and Solution contain no intended admissions or added axioms. The pinned build, axiom audit and exact Python checks passed. Comparator, NanoDa and external Palomar submission remain pending.

## Reproduce the performed checks

```sh
python3 checks/check_route.py
python3 checks/verify.py
python3 lean/scripts/sync_targets.py --check
python3 checks/build_submission.py --check
(cd lean && lake exe cache get && lake build && lake env lean scripts/Audit.lean)
```

The finite checker exhausts 679 rooted ternary shapes with 2–9 leaves, directly checks 47,118 star and 67,020 quartet leaf restrictions, and verifies independent unrooted quartet counts and the actual centroid descent. These checks support the proof; they do not establish the infinite theorem.

The finite checker and archive builder use Python's standard library. Metadata validation in `checks/verify.py` additionally requires PyYAML and jsonschema; `--source-only` omits that dependency and the closed-count checks.

The project pins Lean/Mathlib `v4.37.0-rc1` and follows the repository's `fischer2025-perfect.3-fixing-taxon-extremum` layout. Author: The-Anh Vu-Le. AI-assisted research and source review are disclosed in the metadata. No external author endorsement is implied.
