# GDL research: all optimal repairs, likelihood flow, and labeled distances

Research snapshot: 29 November 2026. This batch follows
[PR #21](https://github.com/vltanh/phylogenetics-open-questions/pull/21) and
[PR #40](https://github.com/vltanh/phylogenetics-open-questions/pull/40).
The catalogue and Fischer reference package now live at the repository root,
rather than under the former `random-notes/` prefix.

## Selection and priority

We checked current open PRs before selecting new questions. In particular,
`chang2013.1` already has a hardness draft in
[PR #28](https://github.com/vltanh/phylogenetics-open-questions/pull/28), and
the duplication/loss counting and PLR questions in the earlier GDL batches
were not repeated.

Three agents worked in parallel. The priority order favors an older exact
algorithmic bottleneck, then a complete repair family with practical support
selection, then a newer distance question with a sharp unrestricted-in-n
characterization.

| Priority | Question | Draft result | Scope |
| --- | --- | --- | --- |
| 1 | [`gorecki2011.2`](../../drafts/gorecki2011.2-fixed-speciation-flow/) | Fixed speciation choices reduce duplication-count feasibility to assignment/flow. Count-preserving uncrossing recovers ancestry. Log-concave branch-count likelihoods, including Poisson, admit a min-cost-flow optimization; enumerate the optional speciation choices for an exact parameterized algorithm. | The operational DrML DLS model. This is not the full continuous-time birth–death genealogy likelihood. |
| 2 | [`swenson2012-gene.1`](../../drafts/swenson2012-gene.1-all-optimal-removals/) | Protected ternary branching enumerates all minimum leaf-removal repairs without duplicates, with counts, marginals and bootstrap tie selection. The number of minimum repairs is at most `3^k`, attained for every `k`. | Arbitrary finite binary gene forests and a fixed binary species tree; `k` is the optimum deletion count. No faster general MinLeafRem decision algorithm or polynomial kernel is claimed. |
| 3 | [`sanchez2024.3`](../../drafts/sanchez2024.3-labeled-rf-diameters/) | A colored quartet-path invariant gives an exact ELRF formula for opposing caterpillars and reaches both proposed diameter bounds: `3n−8` for ELRF and `2n−5` for LRF, for every `n≥3`. | The stated two-label unrooted edit models, including arbitrary intermediate trees and temporary edges. General ELRF computation remains open. |

The original sources are
[Górecki–Burleigh–Eulenstein (2011)](https://doi.org/10.1186/1471-2105-12-s1-s15),
[Swenson–Doroftei–El-Mabrouk (2012)](https://doi.org/10.1186/1748-7188-7-31),
and [Sánchez et al. (2025; WABI 2024 precursor)](https://doi.org/10.1186/s13015-025-00284-8).
Each package credits the relevant later literature and states its exact
formalization boundary. These are research claims, not a certification of
publication priority or independent human review.

## Concrete validation and remaining boundaries

| Package | Palomar targets | Independent executable evidence |
| --- | ---: | --- |
| DrML flow | 9 | 600 tree instances, 1,376 event choices, 7,206 count queries, 4,243 Hall obstructions and 4,195 residual certificates; an original-DP1 hard fixture has an exact `4/3` relaxation gap. |
| All optimal removals | 19 | 4,033 instances, 135,178 deletion states, 5,101 complete optimum outputs and 136,145 witness/completion checks; sharp examples through `k=7`. |
| Labeled RF distances | 11 | Complete colored edit graphs through six leaves; all-pairs ELRF diameters through five leaves; 336 caterpillar coloring pairs; a separate projection checker covers 2,798 states and 17,022 local edits. |

The DrML fixture has a particularly small infeasibility witness: its proposed
five-duplication vector forces both speciation candidates to be selected. One
duplication is then restricted to species branch `ab`, where the vector supplies
zero capacity. Flow returns the exact alternative and a certificate. This is an
algorithmic improvement for the fixed-event stage; unrestricted event-choice
complexity and performance on large data remain open.

All **39** Challenge/Solution signatures and their metadata pass static checks.
The reports are in each package's `checks/package_verification.json`. None of
these checks compiles Lean. Swenson's ordinary-tree/fork conversion and the RF
full-tree/quartet projection remain explicit paper proofs. DrML's established
flow theory, implementation, and resource bounds are also outside the Lean core.

## Routes stopped at the model or tractability gate

### Bonizzoni's minimum duplication mapped tree problem (`bonizzoni2005.1`)

This older question was examined first. Its inclusion-preserving maps and
equality-based duplication criterion differ from the leaf-preserving,
daughter-separation model used in other reconciliation work. Consequently,
ordinary LCA optimality or the known MDP hardness result cannot simply be
transferred. No valid general reduction or improved exact algorithm was
established in this pass. The question remains open, and no result package
or status upgrade is attached to it.

Sources: [journal article](https://doi.org/10.1016/j.tcs.2005.05.016),
[accessible precursor](https://citeseerx.ist.psu.edu/document?doi=c47e46066f43909986260af9a9cec5244e529689&repid=rep1&type=pdf),
and [Wu–Zhang's model comparison](https://pmc.ncbi.nlm.nih.gov/articles/PMC3283320/).
The precursor's set notation needs comparison with the original journal
PDF before diagnosing any discrepancy; this batch does not allege a source
definition error.

### Exact probability updates (`doyon2012.6`)

The [source model](https://doi.org/10.1109/tcbb.2011.64) is the exact
continuous-time Arvestad–Lagergren–Sennblad model. Its probability recurrence
includes slice sizes, ranked histories and isomorphism multiplicities; the
state dimension grows with the gene tree. A fixed-state inside/outside
update theorem would not establish the requested bound. An exact normalized
slice-state update remains to be derived. This route was parked in favor of
the concretely specified DrML count-likelihood problem.

### Faster deletion decisions and kernels (`dondi2014.2`, `dondi2014.3`)

The [existing fixed-parameter algorithm](https://doi.org/10.1016/j.jda.2013.06.001)
already gives a ternary search bound. The new repair package preserves that
decision bound and addresses all-optima enumeration and selection. The
feasible deletion family is not hereditary: further deletion can turn an
apparent duplication into a non-apparent one. Therefore a fixed hypergraph
of the initial forbidden triples is not a sound replacement for recomputing
obstructions. Neither kernel question is marked resolved.

## Review and submission status

The packages follow `fischer2025-perfect.3-fixing-taxon-extremum/`:
PDF/TeX manuscript, Lean source drafts, paper-to-declaration correspondence,
pinned toolchain and manifest, independent Challenge/Solution targets,
Comparator configuration, v0.4 metadata, executable checks, and a source
submission archive with checksums.

The requested workflow does not require compilation. The review category is
**Draft**: mathematical and Lean-source review plus independent finite
checks, with no Lean elaboration, kernel audit, Comparator execution or
Palomar acceptance claimed. The manuscripts explicitly identify any
tree-representation, graph-projection, implementation or runtime argument
that remains a paper proof rather than a Lean theorem.

The source/package checks in `tools/scripts/check_gdl_drafts.py` verify matching
Challenge/Solution signatures, target registration, theorem-free local
Challenge dependencies and proof-admission scans; optional schema validation
uses the official v0.4 metadata schema. `tools/scripts/package_gdl_drafts.py`
reproduces the archives and checks their bytes against the source files.

Detailed computational and static-check receipts are stored with each
package. Finite tests detect model and implementation mistakes; they do not
replace the unrestricted mathematical arguments or pending Lean checks.
