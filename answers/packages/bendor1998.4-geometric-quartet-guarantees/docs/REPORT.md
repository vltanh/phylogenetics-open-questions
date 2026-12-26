# Verification and scope report

This package is **Claimed** for `bendor1998.4`: it gives an unconditional negative worst-case guarantee for every coefficient-only implementation of the geometric reconstruction method in Ben-Dor et al. (1998). It is unpublished project work, not a verified complete literature answer. All fourteen original Lean targets are verified. Those targets cover the algebraic and finite-color components listed below; the full tree-construction and recovery arguments remain in the manuscript.

## Literal question and algorithm

Section 7, p. 388 asks for a performance guarantee for the geometric reconstruction method. Section 4.2 supplies the quartet-weighted Gram objective; Section 4.3 uses its Euclidean embedding and mass-weighted nearest-centroid merging. The output law therefore depends only on the aggregated pair coefficients, labels and algorithmic choices. The theorem permits even the quartet-record count as input. The source's optional fixed Gram-entry cap also depends only on this information whenever feasible; equal-confidence records survive any fixed cutoff below their common confidence. [Original paper](https://doi.org/10.1089/cmb.1998.5.377).

The claim concerns every deterministic binary-tree rule with that information: its approximation-ratio infimum is zero, on unit-weight inputs with at most one observed resolution per four-set and every taxon occurring. The randomized upper bound is one third. Attainment by uniformly relabelling a fixed tree is in the broader coefficient-only class; it is not an assertion about a particular randomized SDP solver. Raw-quartet postprocessing has additional information and lies outside the stated class. Sampled-data guarantees and empirical performance are different questions.

The source's displayed Section 4.2 formula evaluates to minus twice the quartet weight at a crossed antipodal placement. Its immediately following prose says minus four times the weight. The manuscript explains the arithmetic discrepancy and `crossed_placement` verifies the displayed formula's value. No original target was changed to repair a false claim.

## Mathematical review

The reviewed proof uses two binary-prefix coordinates. Uniform shell translations give the three rectangle pair laws; horizontal and vertical boundary mixtures cancel all aggregate coefficients. Clearing rational denominators and assigning disjoint color-sum residue sets produces distinct unit-weight four-sets, preserves zero coefficients and both caterpillar orders, and uses every copy label. A residue has M cubed colorings, while fixing two colors leaves M completions; this is the coefficient-preservation factor.

For a fixed deterministic output tree, repeatedly taking induced caterpillars gives disjoint primary blocks and a bounded remainder. Each leftover label uses one further profile, borrowing leaves from different primary blocks. The supports meet in at most one label, so no four-set is repeated. Both the record count and zero coefficient matrix are fixed before querying the rule. Grafting all primary good witnesses bounds the optimum below, and the two successive limits force ratio zero. Label permutation averaging yields the randomized upper bound, while a uniformly relabelled fixed tree gives the matching one-third lower bound in the broad information class.

The uncapped-SDP certificate follows the actual signed-Laplacian energy identity. A negative-energy direction contradicts optimality by a small trigonometric perturbation. Kernel and pseudoinverse bounds imply the stated within-side and opposite-side centroid distances. The strict 4/3 threshold forces pure merges and recovery. The sign-consistent exact-recovery class uses the per-quartet deficit identity and equality/antipodality propagation. These are manuscript arguments; finite checks and Lean arithmetic components do not replace them.

## Formal coverage

| Manuscript result | Original checked targets | Boundary |
| --- | --- | --- |
| Lemma 2, rectangle laws | `shell_translation` | XOR-shell permutation; product distributions and actual prefix trees remain in the manuscript |
| Lemma 3, cancellation and scores | `boundary_mixtures`, `telescoping`, `zero_coefficients`, `witness_scores` | Scalar identities; actual profile construction remains in the manuscript |
| Lemma 4, unit lift | `color_fiber`, `fixed_pair_fiber` | General additive-group fiber equivalences; four-set encoding and tree-order realization remain in the manuscript |
| Theorem 1, zero/one-third bounds | `ratio_identities`, `deterministic_limit`, `random_limit`, `packing_bound` | Exact ratio/limit arithmetic; induced-tree packing, grafting and permutation averaging remain in the manuscript |
| Proposition 5 and recovery discussion | `rounding_separation`, `local_deficit`, `crossed_placement` | Scalar centroid threshold and objective identities; spectral and clustering correctness remain in the manuscript |

All fourteen original Results, Solution and independent Challenge theorem headers are preserved. The original Lean 4.37.0-rc1 pin, Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, Lake files and original Comparator configuration are unchanged. No admission or new axiom was introduced. Challenge retains only its expected target placeholders.

The sole shared-definition repair adds parentheses around each difference inside the two finite sums defining `boundary`, identically in Defs and Challenge. Without parentheses the original notation placed subtraction outside its binder and did not parse; the intended telescoping-boundary formula is explicit in Lemma 3. All other shared definitions are unchanged. Proof repairs fix the indentation of the shell equivalence record, spell out an additive-group cancellation, and remove tactics invoked after `field_simp` had already closed the goal. They keep the original argument routes. All original manuscript theorem statements and proof environments remain; an author credit and an explicit verification-boundary paragraph were added.

The route check maps each checked component to its parent manuscript label. One recorded difference states that the full main proof uses the lifted-profile lemma whereas the scalar limit targets do not. It records the existing formalization boundary, not a replacement proof of the main theorem. [Fidelity record](../checks/signature-fidelity.json) · [Routes](route_differences.tsv).

## Executed evidence

The pinned full build passes, with all fourteen original targets individually checked for axioms. The import-all audit covers all 82 public/private/generated declarations from both library modules and Solution; only Lean's standard three axioms occur. Comparator accepts with con-ron (9,043 verified declarations), NanoDa and Lean default. The separate all-kernel runtime configuration leaves the original configuration untouched. [Measured receipt and logs](../checks/kernel-verification.json).

The original exact checker passes 120, 2,016 and 32,640 zero coefficient checks at parameters one, two and three. It constructs 48 and 4,160 positive resolved atoms at the first two parameters and checks the indicated exact witness scores. The three-color lift has 1,296 distinct unit-weight four-sets and all 576 observed pair coefficients zero. These are finite verification results, not exhaustive proofs for all parameters.

Official v0.4 metadata validation, registry source inspection, independent definition synchronization, original signature/source hashes, admission scans, module/file limits, route accounting, PDF generation and deterministic archive parity are checked separately. No human peer review or external registry submission is recorded.

## Literature and duplicate screen

Chatziafratis and Makarychev's Corollary C.4 gives UGC-hardness of beating one third for polynomial-time general unrooted quartet optimization. It does not prove the unconditional zero deterministic ratio for the fixed coefficient projection. [Primary source, Appendix C](https://arxiv.org/html/2212.12765v2#A3).

Snir and Yuster's guarantees concern random quartet samples and another reconstruction algorithm. Arvanitakis et al. (2026) analyze a newer SDP/subtree procedure with random classification noise and random samples. Those results do not cover the adversarial sparse inputs here. The signed-Laplacian certificate uses classical cut-SDP ideas, credited to Goemans and Williamson. [Snir–Yuster primary paper](https://math.haifa.ac.il/raphy/papers/quartets.pdf) · [Arvanitakis et al.](https://arxiv.org/abs/2604.17461) · [Goemans–Williamson](https://doi.org/10.1145/227683.227684).

The original catalogue row, canonical drafts and the post-559/578 open/closed/merged PR snapshot were checked for this question and matching geometric-quartet/coefficient titles. Only PR #582 supplies this package. Targeted primary-literature searches found the above background, not an earlier complete fixed-method obstruction. This is a bounded novelty screen, not a proof of novelty. The appropriate status remains Claimed, with no verified literature solution or duplicate identified.
