# Proof map

The [paper](paper.pdf) and its [source](paper.tex) use the labels in [paper_routes.tsv](paper_routes.tsv). [Defs.lean](../lean/AlignmentMargins/Defs.lean) defines the objects. Theorems in [Main.lean](../lean/AlignmentMargins/Main.lean) export the results of `AlignmentMarginsProof` through `AlignmentMarginsResult`. [Solution.lean](../lean/palomar/AlignmentMargins/Solution.lean) gives the corresponding proofs in `AlignmentMarginsChallenge`.

## Lemma 1. Local edits

`shifted_pair_counts` proves row validity, the focal match and intersection sizes, the number of recovered full columns and invariance of the nonfocal matchings. `shifted_size` treats either order of a pair. `shifted_sum` expresses the score for the whole table as a normalized sum with signed changes on selected blocks. `block_direction` evaluates a change against a repeated state. A row is valid when deleting its gaps gives the original list of residue indices in order.

## Theorem 2. Sample law and opposed limits

* `model_mass`, `model_nonneg` and `model_lower` give the site law and a conservative lower bound on each pattern when branch correlations are at most one half. `Model` roots a binary tree at an internal vertex. The unused root parameter may be set to one half. `pair_moment` proves the path product identity via independent increments on the finite state group.
* `iid_reference_regular` assumes measurable pattern events and the finite product law for every initial segment of a stream on a probability space. It proves almost sure convergence of the site score averages and the frequencies of ordered pattern pairs in disjoint blocks. The probability space carrying the stream is an input.
* `box_mixture` realizes a prescribed vector of expected changes. `equal_scores_disjoint_limits` constructs binary trees with disjoint internal splits and deterministic maps of the same input rows. Its proof uses reversed nonfocal labels on caterpillars, rounded type quotas and first occurrences. On every regular stream, the maps eventually give valid tables with identical pair counts, identical column counts and the stated recall bounds. Each off-diagonal score tends to the corresponding model correlation.
* `score_correction` converts scores on nonempty matchings to mismatch frequencies. `corrected_convergence` gives eventual positivity and convergence after the negative logarithm. The pooled SP error formulas, exact quartet assembly and the use of [Atteson's safety radius](SOURCES.md) for neighbor joining are manuscript consequences.

## Proposition 3. Fixed pendant lengths

`short_edge_interval` proves strict reversal of the product comparison and positivity of the smallest adjusted numerator for $0<\mu<s^2/2$ and $s^2u\ge s^2-\mu/4$. `short_edge_reversal` supplies a choice of $u$ strictly between zero and one. The manuscript imposes smaller bounds on $\mu$ for pattern availability and the upper correlation limit. It gives the block realization, comparison with the remaining quartet and the alternative shift preserving the true pairing.

## Lemma 4. Overlap and discrepancy

`mismatch_projection_bound` bounds the discrepancy of any Boolean event on finite nonempty matchings by one minus the intersection size divided by the larger size. `mismatch_exact` attains the bound for the event of falling outside the smaller matching. This sharpness concerns arbitrary Boolean tests. `benchmark_containment` gives containment of the direct reference interval in the transferred mismatch interval.

## Theorem 5. Coverage and tree certificates

* `mismatch_moment` gives the mismatch probability under the site law. `simultaneous_reference_hoeffding` proves the simultaneous bound as a finite sum over gapless data. `mask_noise` allows different positive comparison counts and assumes independence only within each comparison series, bounded observations and a common mean within each series. Conditioning on a random mask and averaging over masks are manuscript steps.
* `simultaneous_transfer` gives deterministic error addition. `matching_interval` encloses the correlation for every nonempty estimated matching on the reference event. Thus choosing alignments after observing the data costs no extra probability budget.
* `quartet_certificate` transfers strict distance comparisons with both rivals. `split_quartet_witness` proves that a strict comparison with either rival gives a separating descendant set under the tree model. `split_cut_certificate` proves that witnesses for every pair of opposing nontrivial cuts imply the proposed internal split. `cut_product` uses the same cut criterion with correlation products. `split_certificate` gives the sufficient condition using all combinations of spanning pair sets.
* `recall_from_certified` bounds normalized false negatives for finite sets when the truth is nonempty and each certified split belongs to both truth and report. The paper counts each split once up to complement and uses $n-3$ for a binary true tree. It explains the connectivity searches, summable budgets and eventual exactness, including the role of eventual containment when false quartet products tie.

## Verification

Run the following from the package root.

~~~sh
(cd lean && lake build && lake env lean scripts/Audit.lean)
PYTHONDONTWRITEBYTECODE=1 python3 checks/verify.py
python3 checks/comparator.py
~~~

[Audit.lean](../lean/scripts/Audit.lean) collects axioms for library and Solution declarations, including private and auxiliary declarations. It writes the proof dependency map to `lean/.lake/route_deps.tsv`. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. [Challenge.lean](../lean/palomar/AlignmentMargins/Challenge.lean) contains intentional statement placeholders. The local [Comparator](../lean/palomar/AlignmentMargins/comparator.json) replay passed the Lean kernel, NanoDa and verified con-ron. The [target generator](../lean/scripts/sync_targets.py) derives wrapper statements, Comparator names and audit references from Main.

The [arithmetic checks](../checks/verify.py) test site probabilities and moments, block allocation, pairwise overlap, product margins, cut searches and the [diagnostic](../code/diagnostic.py). The Python implementation and its rational upper bounds are outside the Lean proof.
