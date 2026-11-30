# Network estimation: second research batch

This batch starts from catalogue revision
`0960bcc7ac47dc7e28b8be676aaefecac5665507` and addresses new questions after
[PR #20](https://github.com/vltanh/phylogenetics-open-questions/pull/20).
Three agents developed different problems in parallel. Selection favors an old,
precise reconstruction problem, followed by general statistical characterizations
with a concrete inference use.

## Selected questions

| Priority | Question | Package | Target and scope |
| --- | --- | --- | --- |
| 1 | `willson2006.1` | [Robust TOM completion](../../drafts/willson2006.1-robust-tom-completion/) | A reconstruction algorithm for every finite TOM network with the source's observed-base condition. Prove a uniform noise radius, recover the entire ancestor order and cover graph, and bound errors in all originating weights. |
| 2 | `flouri2020.5` | [Inheritance moments](../../drafts/flouri2020.5-two-lineage-inheritance/) | Characterize the information about an arbitrary locus-specific inheritance law visible through finitely many lineage choices. Specialize to a complete two-lineage pulse model and an exact two-evaluation likelihood reduction. Full BPP integration remains outside this package. |
| 3 | `allman2022.2`, also `.1` | [LogDet triangle bound](../../drafts/allman2022.2-logdet-triangle-bound/) | Derive a matrix inequality, a determinant inequality and the normalized one-half bound from actual finite replicated site distributions, for any finite alphabet. The full network-coalescent replication construction is a separate model bridge and must not be silently assumed proved in Lean. |

The TOM problem is twenty years old and concerns a complete network class, rather
than a fixed number of taxa. The inheritance characterization applies to arbitrary
probability measures and every finite number of routing choices. The logDet
calculation addresses the specific missing boundary in the source paper and yields
a stronger matrix compatibility condition.

## Source interpretation and prior work

Willson's [original paper](https://doi.org/10.1007/s11538-005-9044-x) uses a proper
ancestry graph, a most recent common ancestor operation of breadth two, and
nonnegative originating weights. Its reconstruction base contains the root, all
leaves and every vertex of outdegree one. These observations are part of the
problem specification; leaf-only recovery is not substituted for them. Zero-weight
hybrids are allowed, while their two parents have positive originating weights.

[Flouri et al. (2020)](https://doi.org/10.1093/molbev/msz296), in “Variable
Introgression Probability across the Genome”, propose allowing inheritance
probability to vary among loci. A single draw is shared by the ancestral lineages
of a locus. Integrating a global beta prior is a different operation. The package
keeps demographic parameters and the conditional observation kernel independent
of that locus-specific draw, and records that assumption explicitly.

[Allman, Baños and Rhodes (2022)](https://doi.org/10.1007/s00285-022-01734-2),
Proposition 9, already attain every normalized sister distance strictly between
zero and one half for a three-taxon network with a `3_2`-cycle. The unresolved
dashed extension in Figure 13 lies beyond one half. Thus proving that such a cycle
can sometimes be detected would duplicate a result already in the source. The
new target is the missing upper bound. Mere exchangeability of two sisters does
not imply the needed inequality; arbitrary finite replication is essential.

## Candidates screened, deferred or superseded

| Question | Finding and next step |
| --- | --- |
| `nanuq.5` | [TINNiK (2024), Appendix C.2, Propositions 5–6](https://doi.org/10.1186/s13015-024-00266-2) already derives the singular three-line likelihood-ratio distribution and its density. Re-deriving this as a new solution would duplicate published work. |
| `jin2006.3` | Independent inheritance variation collapses to means when a block makes one displayed-tree choice. This observation alone is too elementary for a standalone contribution. A shared draw governing several independent choices introduces higher moments; the Flouri package studies that distinction. |
| `kannan2014.1`, `.2` | A possible augmentation argument converts a non-root branching event into a reticulation event using a contemporary tree edge, increasing the reticulation count by one while retaining the original network as a displayed subnetwork. The [ranked tree-child construction of Bienvenu, Lambert and Steel](https://www.normalesup.org/~bienvenu/articles/BienvenuRSA2022.pdf), especially Proposition 3.5, already supplies closely related operations. Novelty and the complete graph-surgery proof were not established in this batch; no new solution is claimed. |
| Triplet reflection questions | [Van Iersel and Kelk (2011)](https://doi.org/10.1007/s00453-009-9333-0) already give polynomial algorithms for fixed-level reflection. An unrestricted recognition or hardness result needs a new argument; no replacement of that question by a fixed-level special case is claimed. |
| `willson2012.1` | [PR #16](https://github.com/vltanh/phylogenetics-open-questions/pull/16) independently extends known-inheritance inversion to arbitrary-indegree normal networks with a displayed-tree bridge. This batch avoids duplicating that work. |

## Verification record

The packages pin Lean `v4.37.0-rc1` and Mathlib revision
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. All library and independent
Challenge/Solution modules compiled locally. Axiom audits passed for 125
declarations, using only `propext`, `Classical.choice` and `Quot.sound`.
All 67 submitted statements passed exact source-alignment checks; their shared
local definition modules contain no project theorems, new axioms or proof holes.
Each `formalization.yaml` passed the official v0.4 schema. Every PDF page was
visually reviewed, and different agents independently checked all three
paper–proof correspondences.

Independent code checks passed: 52 TOM source graphs and 468 noise trials; 714
inheritance moment/rule cases; and exact replicated-law/screening regressions plus
120 numerical NMSC/GTR-mixture examples for logDet. These programs are reference
implementations, not verified extractions of the Lean developments.

The workflow `.github/workflows/network-estimation-round2.yml` repeats the build,
axiom audit, statement checks and executable checks, then runs the sandboxed
Palomar comparator with Lean and NanoDa. The comparator reuses pinned trusted
dependency packages and rebuilds project modules and Lake configuration artifacts.
It is not a run with an entirely absent `.lake` directory. The current CI outcome
and retained JSON reports are recorded on the enclosing PR; configuring this
workflow alone is not a claim that its checks have passed. Local verification
details and axiom logs are included under each package's `docs/` directory.

The source papers, exact formal hypotheses, proof boundaries and remaining open
work are recorded in each package. Publication priority and the mathematical
model interpretation still require independent review; the papers do not claim
author endorsement or human proof review.
