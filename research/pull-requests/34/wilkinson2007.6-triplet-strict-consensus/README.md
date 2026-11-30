# Strict triplet-fit consensus can retain a triple contradicted by every input

Question **wilkinson2007.6** (2007), especially its remaining starred
co-Pareto/sub-Pareto conjecture. Four **distinct**, equally weighted binary
input trees on six taxa have a unique triplet-fit optimum. It displays
`02|1`, although two inputs display `01|2` and two display `12|0`.
The unsupported relationship survives the strict consensus of all optima.

- [Draft paper](docs/paper.pdf) · [LaTeX source](docs/paper.tex)
- [Lean definitions](lean/TripletStar/Defs.lean) · [global certificate](lean/TripletStar/Certificate.lean)
- [main proof](lean/TripletStar/Main.lean) · [uniqueness and contractions](lean/TripletStar/Topology.lean)
- [replication and robustness](lean/TripletStar/Replication.lean) · [arbitrary contractions](lean/TripletStar/Contractions.lean)
- [Palomar Challenge](lean/palomar/TripletStar/Challenge.lean) · [Solution](lean/palomar/TripletStar/Solution.lean)

## Established mathematics

The four input trees are:

```text
(((((0,5),4),3),1),2)
(((0,5),(1,(2,4))),3)
((0,4),(1,(2,(3,5))))
((0,1),(2,(3,(4,5))))
```

The unique optimal topology is `(((((0,5),4),3),2),1)`.
Its score is **40** of the 80 input-triple occurrences. Every other binary
topology scores at most **39**. Each of its four nontrivial clusters is
forced at every optimum, and every proper contraction scores at most **38**.

The proof uses five 64-entry bounds and structural induction over every
valid recursively defined tree. It does not assume an enumerated candidate
list is complete. Strict consensus is the intersection of **clusters**,
which matters: intersecting rooted-triple sets would be a different rule.
Cluster laminarity plus a finite maximal-chain certificate proves uniqueness
of the optimum topology. The source model permits harmless unary/empty
branches; uniqueness is equality of nontrivial cluster systems.

For every `k ≥ 1`, repeating the entire four-tree profile `k` times preserves
this unique optimal topology and gives optimum `40k`. Omitting any forced
cluster costs at least `k`. Adding a nonnegative integer score term bounded
by `M < k` therefore cannot remove any of the forced clusters.

This is a deterministic counterexample to a consensus axiom. It does not
claim inconsistency under the multispecies coalescent or evaluate a software
heuristic.

## Novelty and source audit

Wilkinson et al. (2007), Appendix p. 337, define the star as strict consensus
of all optimal trees and conjecture co-Pareto/sub-Pareto for triplet fit*.
The tied example in PR19 settles a different, unstarred issue; this example
forces the unsupported edge in every optimum.

The quartet counterpart is **already published**: Lafond and Scornavacca
(2017), Theorem 14 and Appendix B.2, give a unique quartet optimum rejecting
a unanimous quartet. That also refutes starred quartet co-Pareto/sub-Pareto.
The catalogue's .4/.7 entries should credit this result. Our quartet search
was stopped after finding it; [parked notes](docs/parked-quartets.md) preserve
the independently found witness without claiming a new quartet resolution.

No earlier resolution of the specific starred rooted-triplet conjecture was
located in the sources examined. That is a search outcome, not a guarantee
of novelty. See [source notes](docs/sources.md).

## Formalization status and exact boundary

**Manually reviewed Lean draft; compilation was deliberately not run.**
Proof modules and the supplied Solution contain no `sorry`, `admit`, custom
axioms, or `native_decide`. The Challenge has eighteen intentional placeholders.
The exact checks and static statement comparisons below passed. Lean
elaboration, kernel checking, the axiom audit, NanoDa, and Comparator have
not been run; the package is prepared for those gates and does not claim
Palomar acceptance.

| Paper result | Lean draft declaration |
| --- | --- |
| Certificate inequalities | `split_certificate`, `avoiding_certificate` |
| Structural bounds | `rawScore_le_upper`, `rawScore_le_avoiding` |
| Global optimum and attainment | `fitScore_le_40`, `witness_score` |
| Four forced clusters | `optimizer_forced_clades` |
| Unique rooted topology | `optimizer_unique_topology` |
| Starred failure, including arbitrary contractions | `retained_strict_consensus_counterexample` |
| Every proper contraction loses | `proper_contractions_lose` |
| Arbitrarily many input trees | `retained_repeated_score`, `retained_repeated_maximum`, `retained_repeated_forced` |
| Score perturbation bound | `retained_perturbation_robustness` |

The Lean model covers **arbitrary multifurcating candidates in contraction
presentation**: any valid binary refinement plus a predicate choosing its
retained clusters. A triple is present exactly when a retained cluster
separates its pair from its outgroup. `Contractions.lean` proves that the
score cannot exceed the base refinement's score; an optimal base has exactly
the witness clusters; the retained score reduces to one of the sixteen
witness contractions; and every optimal candidate retains all four edges.
The starred theorem therefore quantifies over all those candidates, not
only binary outputs. Replication and robustness are also proved for this
presentation. The separate `verify_nonbinary.py` check independently
confirms the result using recursive set partitions. A separate isomorphism
to a graph datatype is standard background, not a claimed Lean theorem.

## Reproduce the completed checks

```sh
python3 checks/verify.py
python3 checks/verify_nonbinary.py
python3 lean/scripts/check_alignment.py
```

The first script uses only the Python standard library, regenerates support
from the inputs, verifies all five certificates, enumerates 945 binary trees,
and checks all 16 contractions. The independent second script uses recursive
set partitions and direct cluster scoring on all 2752 rooted phylogenetic
trees including multifurcations. It finds the same unique optimum and gap.
The third compares all eighteen Challenge/Solution statement headers, checks their
canonical definitions boundary, and rejects proof placeholders.

## Prepared verification commands

```sh
cd lean
lake update
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/TripletStar/comparator.json
```

Lean and Mathlib are pinned to `v4.37.0-rc1`. The mathematical proof modules
use Lean's standard library. Mathlib supplies the normal project environment
for the submission tools. These commands were **not run** in this draft.

The Palomar project path is `wilkinson2007.6-triplet-strict-consensus/lean`.
The Challenge imports only `TripletStar.Defs`, a theorem-free module, so it
shares the exact model without importing the claimed proofs. The Solution
imports the proof library and proves identical target statements.

## Credits

The-Anh Vu-Le directed the work. OpenAI Codex drafted the construction,
mathematics, Lean source, manuscript, and checks. The additive split-bound
proof pattern was adapted from the earlier triplet package in PR19; the
four-input construction, forbidden-cluster certificates, uniqueness,
contractions, and replication results are separate. No human review or
original-author endorsement is claimed. License: Apache-2.0.

## Submission bundle

[submission.zip](submission.zip) contains the manuscript, Lean project, Palomar
files, checks, and license. [SUBMISSION.md](SUBMISSION.md) gives the project
path, entry points, and pending formal validation commands.
[MANIFEST.json](MANIFEST.json) records the bundled source hashes.
