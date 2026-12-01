# Source, novelty, and model audit

Research date: 29–30 November 2026 UTC. The manuscript uses the user-facing date 29 November 2026.

## Primary question and transcription correction

[Collienne, Elmes, Fischer, Bryant, and Gavryushkin (2021), *Discrete coalescent trees*](https://doi.org/10.1007/s00285-021-01685-0), [open full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC8571255/), Section 4.2, explicitly asks whether its ranked-caterpillar complexity can also be achieved in DCT_m. The typeset bound is **O(n√(log n))**, as confirmed by Corollary 2 and its cited inversion algorithm. `questions.tsv` instead writes O(√n log n). We correct this only in the new directory; the catalogue is unchanged.

The source’s Theorem 3 explicitly proves caterpillar convexity in **DCT_m**, not only RNNI. This supplies an entirely caterpillar shortest path for every discrete endpoint pair. It does not assert that the forward FindPath+ witness remains a caterpillar; that stronger assertion would be false and is not used.

The discussion accompanying Algorithm 3 on page 12 explicitly proves that the distance is unchanged when the ceiling is increased above the maximum endpoint root height. This identifies the unbounded formal unit graph with every admissible bounded DCT_m. The finite-ceiling equality is published background, not a new kernel claim.

The source’s Theorem 4 gives ranked distance as strict parent-rank inversion count minus a record correction. Its displayed correction-set quantifier appears to include the leaf itself, which would compare a rank strictly to itself. The immediately following prose explicitly excludes the leaf and includes its *other* cherry leaf; the proof and examples use that interpretation. The implementation follows this explanatory definition, with independent comparisons to a direct set calculation.

## Inversion backend and computational model

[Timothy M. Chan and Mihai Pătraşcu, *Counting inversions, offline orthogonal range counting, and related problems*, SODA 2010, 161–173](https://people.csail.mit.edu/mip/papers/invs/paper.pdf), Corollary 2.1, proves the deterministic O(n√(log n)) inversion bound. Section 1.1 specifies the word-RAM model; Section 2.1 includes the table precomputation and deterministic implementation. The permutation here already consists of integers 0,...,n−1. No sorting of large event times is required.

Theoretical time is measured in words of O(log m+log n) bits, large enough for times, labels, and the O(nm+n²) distance. The supplied backend is Fenwick counting, with O(n log n) time and O(n) space. We do not present a Fenwick implementation as attaining the theoretical square-root logarithm.

## Companion results included with attribution

`lean/TimeTreeLimit/{Defs,Program,Norms,Walks,Metric,IntegerPaths,UnitGrid}.lean` come from this project’s `collienne2021-discrete.5-l1-discretization` draft and include compatibility fixes for the pinned Lean toolchain. They prove exact staircase conjugacy, continuity, legal unit expansion, finite-walk quantization/projection, and the metric limit from literal integer-grid shortestness. They are replayed inside the standalone package. The companion is an unpublished AI-assisted research draft.

The package also includes all nine `lean/CompressedDCT` modules from the `.2` companion with local compatibility fixes. They prove exact stable-gap compression, clock legality, raw topology transitions, and suffix-aware trace assembly. The clock-program correspondence is a paper-level argument.

`checks/reference_dct.py` is the attributed independent comparison engine from the companion `.2`/`.5` work. The new production algorithm does not call it. The small-state BFS checker does not use this engine or the candidate formula to create its graph.

### Matching the fixed clock program to FindPath+

Number occupied ranks from zero. At the start of phase `i`, all lower ranks have
their target clusters and times. Write `r` for the target time at rank `i`. Clearing
the preceding target-empty times by Algorithm 3, lines 9–13, changes a suffix
clock `u[j]` to `max(u[j], r+j-i)` for `j ≥ i` and charges exactly the sum of the
increments. This is `Event.raise i` at spacing one. If there are no empty target
times to clear, strict ordering already implies the same lower bounds.

At time `r`, Algorithm 3, lines 3–8, lowers the active MRCA for the next target
cluster. While its occupied rank is `j > i`, length moves first lower its time to
`u[j-1]+1`. The following NNI or rank move lowers the MRCA rank to `j-1` and
preserves the occupied clock vector. These moves are `Event.cross` at the
slot `j-1`, with total cost `u[j]-u[j-1]`. At rank `i`, the MRCA descends the
remaining empty times to `r`, exactly `Event.settle i`. Both operations preserve the
fixed target prefix. The phase invariant therefore holds for every valid
integer clock pair. The ranks of the active MRCAs and the choices of
occupied-rank moves depend only on the current ranked topology and target
cluster. Thus the same event sequence works for all clock pairs, and its
crossings are the ranked FindPath moves.

Published FindPath+ shortestness gives the value for the fixed schedule.
Published DCT caterpillar convexity supplies a shortest witness in the
caterpillar graph at that same value. This establishes the paper-level
instance of the `source` premise in `CaterpillarDistance.dct_caterpillar_formula`.
[Collienne et al., Algorithm 3 and Theorems 1 and 3](https://doi.org/10.1007/s00285-021-01685-0).

## Actual tree representation and geometric foundation

[Gavryushkin and Drummond (2016), *The space of ultrametric phylogenetic trees*](https://doi.org/10.1016/j.jtbi.2016.05.001), Section 5, gives ordered-time chambers and equal-time face gluings. The original metric there is Euclidean; our auxiliary intrinsic L1 metric is stated explicitly.

[Moulton and Spillner (2025), *Spaces of ranked tree-child networks*](https://doi.org/10.1007/s00285-025-02265-2), after Theorem 3.2 and Fact 4.1, gives the maximal coalescent-chain encoding of ranked trees and one-intermediate-partition RNNI adjacency, crediting the 2021 DCT supplement. For caterpillars this is precisely the chain of nested prefix clades. Swapping the first two ordered leaves leaves every clade unchanged; later adjacent swaps are the elementary caterpillar NNIs. Tied ranked refinements identify the same attachment profile.

The only generic interval geometry exposed as a background principle is finite subdivision of [0,1] under a finite closed affine interval cover. It is the elementary fact obtained by sorting all affine boundary points. The new formal sources instantiate the affine inequalities for every leaf order, construct the actual finite fine-chamber walk, and prove exact length preservation. They do not assume the desired caterpillar distance formula or a special caterpillar atlas isometry.

## Existing-work and literature checks

The coordinating agent refreshed all 251 repository PRs into `batch3_pr_index.json`. Exact connected-GitHub searches of all PR states and branches found no earlier `collienne2021-discrete.1` attempt. Searches for `collienne` branches found only the existing companion `.2` and `.5` branches. No catalogue or existing question directory was reused for this new result.

Primary-source literature searches included the exact question, discrete coalescent caterpillar distance formulas, the authors’ publication list and thesis, and later DCT/caterpillar references. Additional searches checked intrinsic L1 tropical-hyperplane metrics and distinguished unrelated histogram/tree-edit caterpillar distances. No later primary source solving this DCT caterpillar problem or giving this exact formula was identified. This is a bounded search record, not a guarantee that no unpublished or unindexed solution exists.

## Claims excluded

No new result is claimed for the published ranked inversion formula, Chan–Pătraşcu counting, DCT caterpillar convexity, or FindPath+ shortestness. No Euclidean exact-geodesic algorithm, general-tree subquadratic bound, external human review, Palomar submission, or acceptance is claimed.
