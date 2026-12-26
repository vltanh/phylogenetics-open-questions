# Mathematical and source review

## Status

The construction agent reviewed the proofs and checked selected Mathlib APIs against source at commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. A separate weighted-support research agent reviewed the actual-tree model, clade event, restriction proof, parity-law bridge, full-mask sufficiency and centering. The root research agent independently reviewed the paper and principal law/centering definitions. No mathematical defect was found in these reviews. One source issue was corrected: real division requires a `noncomputable` definition context at the pinned Mathlib version.

**No Lean compilation, elaboration, kernel verification or axiom-dependency measurement was performed.** Remaining elaboration issues are possible. “Complete proof draft” means every solution declaration has an explicit proof term or tactic proof with no deliberate admissions; it does not mean the kernel accepted it.

## Paper correspondence

| Paper item | Formal source | Review focus |
|---|---|---|
| Two-comb definition | `Defs.lean`: `Tree`, `join`, `comb`, `bicomb` | Literal rooted binary tree, empty-child suppression |
| Validity and full leaf set | `Trees.lean`: `valid_bicomb`, `leaves_bicomb` | No repeated leaves; every taxon present |
| Lemma 2 restriction | `restrict_bicomb_flip` | Missing taxon flip disappears from both filtered combs; empty/singleton cases included |
| Lemma 2 clade event | `bicomb_clade_rule` | Root cannot equal proper C; suffix clades in the two block orders |
| Lemma 3 cancellation | `signed_cancel`, `proper_restrictions_equal` | Explicit flip equivalence; equality for every tree test function |
| Lemma 3 gap | `signed_clade_sum`, `clade_gap` | Isolated mask plus cancelling subcube; gap 2/2^n |
| Theorem 1 | `Laws.lean`: `Law`, `parityLaw`, `complete_coverage_iff` | Genuine nonnegative normalized full-tree laws, positive full-mask selection, explicit counterexample |
| Theorem 4 | `Main.lean`: `centered_witness` | Actual common two-point mixture; probabilities straddle 1/2 |
| Theorem 5 | `Bootstrap.lean`, `bootstrap_separation` | Bernoulli recursion, derived first/second moments, pointwise tail bounds |

The universal theorem takes duplicate-free lists `c,d` covering the taxon type; every finite nontrivial clade supplies such lists by enumerating it and its complement. This is a setup choice, not an additional coverage condition. Ordered child representatives are used in Lean; the construction and event statements are insensitive to child order, and the independent checker canonicalizes unordered children.

The formal mask theorem is algebraically stronger than the statistical statement: `w` may contain arbitrary real entries, and the criterion is nonzero weight at the full mask. For a known normalized nonnegative mask law, nonzero means positive, giving exactly the paper's criterion. The tree law itself always has nonnegative weights summing to one.

The paper's statements about a finite empirical representation concern the explicitly constructed rational witnesses. The universal law model uses arbitrary real weights. The paper does not claim a formalization of literature priority, confidence calibration, or a general supertree algorithm.

## Source checks

`lean/scripts/package.py --check` checks the independent Challenge and Solution byte-for-byte against generated source snapshots, with exact copied target signatures and model definitions. Both import only Mathlib. The nine intentional Challenge holes are counted; every modular source and the Solution are scanned for proof holes, added axioms and unsafe implementation declarations. This source audit is distinct from Lean checking.

The comparator includes all numbered central claims, allows only the ordinary standard axiom ceiling, and is supplied for a subsequent checking stage. `scripts/Audit.lean` contains the intended transitive-axiom inspection commands but was not run.

## Independent exact experiments

`checks/verify.py` implements unordered binary trees independently from Lean, recursively computes clades and restrictions, and compares complete restricted-tree probability maps using `fractions.Fraction`. It checks every nontrivial clade for n=3..6 and three sizes for each of n=7,8,9. It also checks mask-flip equality and the centered mixture, then computes binomial probabilities directly using binomial coefficients, independently of Lean's Bernoulli recursion. The recorded run passed 103 families, 7,153 proper-restriction distribution comparisons and 160 bootstrap parameter cases.
