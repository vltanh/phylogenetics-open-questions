# Source, model and proof review

Reviewed 1 December 2026 against original PR #565, head `cd8eefeec52a4fceb2e47214c7cd68c7fcbeda6e`.

## Literal original question and published answer

The full CPM 2001 source, Section 9, p. 255, asks whether minimum quartet inconsistency admits a reduction to problem kernel. Its input is complete: exactly one resolved topology for every four-taxon set. Its output is a binary unrooted labelled tree, and its objective counts disagreeing quartets. It does not require a particular pendant-group reduction or the preservation of every optimal topology.

The full [Wu–You–Lin 2006 paper](https://doi.org/10.1016/j.ipl.2006.05.013), pp. 169–171, proves polynomial exact reconstruction for at most `cn` errors for every fixed positive constant `c` (Theorem 2.4). Lemma 2.2 finds an anchor involved in at most `4c` errors. Lemma 2.3 repairs the other observations once anchor quartets are correct. The algorithm enumerates the bounded set of anchor errors and their two alternative resolutions, resolves remaining anchored conflicts and constructs a tree. The complete input and error-count objective agree with the original question. Every candidate can be checked against the full input, so a candidate accepted within the budget certifies YES on arbitrary inputs; completeness is needed only in the stated low-error regime.

For any fixed positive coefficient delta, retain instances below `ceil(delta*k)` taxa. Above it, the budget is below `n/delta`, so choose the published constant at least `1/delta`, run its polynomial algorithm and return a fixed YES or NO instance on at most five taxa. This kernel corollary is our inference from the published reconstruction theorem; Wu, You and Lin do not state it using kernel terminology. It proves the paper's arbitrary fixed linear-coefficient kernel consequence. The degree of the polynomial may depend on that coefficient. This is a complete verified published answer to the historical existence question. It does not establish literature publication or priority of our additional pendant-group theorem.

The original catalogue and PR material, quartet cleaning, low-error quartet reconstruction, common pendant-subtree reductions and quartet editing were searched. No exact duplicate of the combined certified-table quotient, arbitrary retained-member truncation and sharpness result was identified. That extension remains a complete unpublished **Claimed** result, with machine-verified artifact. A bounded duplicate search is not a novelty guarantee. [Source hashes and reviewed pages](../checks/source-review.json) record the primary material used.

## Original model and target fidelity

The original nineteen definition expressions are unchanged, together with `Tree`, `Instance` and `Table`. The only definition-file additions are a `noncomputable section` and a local `Classical.propDecidable` instance, needed for the original `Finset.filter` predicate and `Finset.toList` definitions to elaborate. They are copied independently into Challenge. The sole statement-text repair adds spaces before `max`, preventing the lexer from interpreting `≤m` as a different notation. No mathematical assumption, quantifier, cost, index range, or conclusion changed.

All ten original headers are checked against the archived PR by [the fidelity receipt](../checks/target-fidelity.json), normalizing only whitespace and the already-qualified `PendantKernel.Tree` alias. Header parsing accounts for every theorem and checks that none is accidentally truncated. Challenge imports only Mathlib and independently repeats the original mathematical definitions. Its ten placeholders are isolated from Solution. [The enforcing source checker](../checks/source_audit.py) checks all this, fixed source hashes, proof hygiene, pins and v0.4 schema validity.

`Tree` has a tip at each taxon and a binary fork. Every taxon, including outside labels, is an explicit leaf. Unlike an outgroup-rooted representation that omits one leaf, this model has no implicit taxon 0. `valid` enforces distinct leaves and the exact input set. A clade realizes either side of a quartet split, so suppressing the degree-two root gives the usual unrooted quartet display. The formal proofs use the original clade and rooted-triple tests directly. `wellFormed` means every four-set chooses exactly two of its labels. `score` counts precisely the quartet disagreements, or the original product of supplied multiplicities in the weighted case. The infimum is over costs of actual valid original trees; existence and attainment are proved for every nonempty taxon set.

A certificate requires a proper group with at least two members, an actual valid rooted tree, agreement on internal quartets and rooted triples against every outsider, pairing of two members against two outsiders, and member-independent preference on three outsiders. A partition supplies genuine disjoint groups covering all taxa. These conditions are input properties, not hidden assumptions of the quotient conclusion.

## Completion of every original obligation

| Original target | Concrete proof supplied |
| --- | --- |
| `recognition` | Choose an outsider and one leaf on each side of the actual certificate root. Rooted-triple and two-inside conditions prove the explicit candidate contains exactly the group. |
| `graft_score` | Actual graft leaves are distinct and cover the input. Clades from inner and outer trees characterize displayed quartets. A repeated-group quartet is always correct; each four-group transversal has the original quotient preference. Exact finite fibre cardinalities give the product of group sizes. |
| `quotient_value` | A quotient optimizer attains an original cost by actual grafting. Conversely select one member per group, restrict an arbitrary original tree, and relabel to representatives. Double counting the full selector family gives the paper's finite averaging inequality. Positive selector cardinality can be cancelled. Both inequalities are between original infima attained by actual trees. |
| `deletion` | Restrict each actual certificate to the retained set, allowing singleton remnants. The old group projection is an injective relabeling between the new and old representative sets. Preferred quartet splits transfer through it. Capped products and sums preserve pointwise quotient costs; exact quotient equality and actual tree restriction give both directions. This covers any permitted retained subset, including changing representatives. |
| `sharp_threshold` | Construct a valid rooted tree on any group of size `k+1` disjoint from four anchors. Start with its actual graft's displayed complete table and replace only the outside quartet and one-member preferences by the sharp word. Repeated-group observations retain a genuine certificate. The weighted five-taxon quotient has optimum exactly the group size. Restricting the certificate after any single deletion gives optimum `k`, including singleton remnants at `k=1`. |

The other five original targets also compile: the oracle kernel case split, capped multiplication, capped products and sums, and the explicit sorted private-word table. All five original admissions have been completed without extra hypotheses.

The finite sharpness proof has a complete enumerator for every valid original five-taxon `Tree`, with distinct labels and any root or child order. Its exhaustive private-error certificate uses trusted `decide +kernel`, not `native_decide`. This implements the paper's finite classification by all five placements on each of three four-taxon backbones. An explicit valid tree attains private error one and has zero outside error. Relabeling transports the result to any representative label at least four. Every stage is connected back to the original definitions; an abstract signature table alone is not assumed to classify trees.

The quotient follows the paper's finite-averaging route. Capping and sharpness follow the stated constructions. The [proof-route check](paper_routes.tsv) finds all four paper theorems with zero route differences, checking the deletion and sharpness parts of Theorem 4 separately. Supporting helper lemmas package the clade geometry, representative replacement, selector counts and finite classification. No replacement hypothesis or realization oracle is added to the five completed targets.

## Formalization boundary

All ten original Lean targets are complete. `kernel_correct` intentionally retains its original explicit decision-oracle hypothesis. The published low-error reconstruction implementation and its polynomial runtime are verified by reading the full source, rather than re-proved as extra Lean targets. The Lean statement uses a natural-number reciprocal cutoff; the paper's arbitrary real positive coefficient follows by choosing a sufficiently large fixed integer. The polynomial count of recognition candidates follows directly from the proved candidate formula. Reconstruction of a candidate rooted tree from its anchored triples, runtime bounds and optimizer-lifting extraction are paper or implementation-level arguments, outside the original ten declarations. The Python implementation checks certificates explicitly. These stated boundaries do not leave an original target unfinished and do not change the mathematical completeness of the paper's answer.

The reduction preserves optimum below the budget threshold. It need not preserve the number or identities of all optimal topologies. No weighted input generalization beyond the defined product-weight quotient is claimed.

## Reproducible checks

The original PR used Lean `v4.36.0` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The repaired project was ported to Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, with a matching resolved dependency manifest. All reported verification uses the latter pins. Comparator configuration replaces the unsupported `external_kernels` mapping with `enable_nanoda=true`; its targets and permitted axioms are unchanged. The executed checks use NanoDa and Lean default, and no Con-Ron acceptance is claimed.

- Full pinned build and all ten original selected-target axiom audits pass in batch 3952 and the independent root replay, batch 3659.
- The enforcing whole-library audit checks **741 declarations**, including private and auxiliary declarations. Every dependency uses only `propext`, `Classical.choice` and `Quot.sound`.
- One sandboxed Comparator run exits zero and records both NanoDa and Lean default-kernel acceptance for all ten original targets.
- The original implementation checker passes ten exact compression comparisons, thirty capped comparisons, three disjoint-group quotients and the sharp four-outside word.
- A separate edge-insertion graph enumerator and additive-distance quartet test reconstruct every one of the 945 seven-taxon trees and their 33,075 quartet observations. Across all 81 private partner words it checks 162 exact weighted quotients and 891 capped comparisons over every kept subset. It verifies the complete fifteen five-tree private-error list and every deletion in the size-two and size-three sharp families.
- Source/header/copy/schema checks, all four paper proof routes, PDF rebuild/inspection and deterministic archive checks are recorded with portable receipts.

Only Challenge contains its ten intended placeholders. Neither those placeholders nor any custom axiom enters Solution. The [machine receipt](../checks/kernel-verification.json) and [runtime records](../checks/runtime/) give the exact verification outcome. The earlier finite-set certificate prototype exceeded a memory cap and was not accepted; the final complete list certificate and final kernel replays succeeded. This is machine verification plus agent source review, with no independent human or source-author endorsement.

## Follow-up work

The rule can be compared experimentally with quartet cleaning and conflict-based exact algorithms on larger complete inputs. A formal extraction of the polynomial recognition routine and deterministic selection of a best representative would turn the mathematical preprocessing proof into a fully certified executable. These are implementation extensions to the completed ten-target artifact.
