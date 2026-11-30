# Unrooted MDC fails on every binary species-tree shape with at least six taxa
**Question status:** **Partial** — `alanzi2017.1` (the broad behavior question). **Claimed (solved)** — `alanzi2021.1` (existence of misleading lengths for every six-to-eight-taxon shape, proved here for every shape with at least six tips). These labels do not assert an all-parameter classification. Lean remains source-reviewed and uncompiled.

For **every rooted binary species-tree shape with at least six taxa**, this research draft constructs finite positive multispecies-coalescent branch lengths for which unrooted minimize-deep-coalescence (UMDC) strictly prefers a wrong root eventually almost surely. The competing root preserves the **entire correct unrooted species topology**. Thus supplying that topology does not remove the inconsistency.

The five-taxon inconsistency was proved by [Alanzi and Degnan (2021)](https://doi.org/10.1371/journal.pone.0251107). This directory extends their argument to every larger shape, including their explicit six-to-eight-taxon open question. It advances the broad catalogue question `alanzi2017.1` and resolves the existence question `alanzi2021.1` within the same result. It does not claim the published five-taxon result as new.

Read the [paper](docs/paper.pdf), its [LaTeX source](docs/paper.tex), the [selection and prior-work record](RESEARCH.md), and the [verification/correspondence record](VERIFICATION.md). The paper and Lean sources were written and independently source-reviewed by AI agents. **Lean was not compiled or kernel-checked**, as requested. The status is a substantive, source-reviewed proof draft with independent exact computations, not completed formal verification.

## Result and proof

The central identity concerns the actual minimum over **all** gene-root edges. If each gene block and corresponding species block have the same disjoint taxon set, then

\[
\operatorname{UMDC}(g[G_i],s[S_i])
=\operatorname{UMDC}(g,s)+\sum_i\operatorname{XL}(G_i,S_i).
\]

The internal block trees may disagree. A direct lineage-count argument moves any root inside a common pendant block to its attachment edge without increasing cost. This proves the identity without assuming that a minimizing gene root respects the blocks.

Every binary shape with at least six tips has a pendant quotient of one of these five-tip forms:

- Caterpillar: `((((A,B),C),D),E)`.
- Balanced: `(((A,B),C),(D,E))`.

The competing root is `(((A,B),(D,E)),C)`. A path of four edges produces the first quotient. If no such path exists, a tree with at least six tips has root sides that can be reduced to a triple and a pair, producing the second. The five-tip pseudocaterpillar has neither quotient; this makes six sharp for this **quotient criterion**, without asserting consistency of the five-tip pseudocaterpillar.

Let `X = exp(-x)`, `Y = exp(-y)`, `Z = exp(-z)` for the three retained core edges. The published quintet laws, with costs recomputed from the full root search, give gaps

\[
\delta_C=\frac{XY^3(5+Z^6)}{15},\qquad
\delta_B=YZ\left(\frac23+\frac X3+\frac{XY^2}{5}\right).
\]

Both are positive at every positive finite core length. At `x = y = z = log 2`, they are `107/5120` and `103/480`.

For any gene tree, the absolute score difference between truth and this competitor is at most `B_C(n) = 2(n-2)` or `B_B(n) = n-2`. Internal species clades cancel at each fixed gene rooting; taking minima retains the bound. If the `r ≤ 5` nontrivial blocks each have an isolation stem of length `T`, the classical Kingman collapse bound gives failure probability at most `3r exp(-T)`. The explicit sufficient threshold

\[
T\geq\log\frac{6r(\delta_K+B_K(n))}{\delta_K}
\]

retains expected score advantage at least `δ_K/2`. The finite-sample probability that truth beats or ties the competitor is at most

\[
\min\left\{1,\frac{4B_K(n)^2}{m\delta_K^2}\right\}.
\]

The strong law then excludes truth eventually almost surely, independently of tie-breaking. This is an existence result for lengths on every shape; it does not assert inconsistency at every length assignment on larger trees.

## Complete five-taxon behavior

The follow-up proves an exact rule for **all 105 rooted five-taxon candidates**, with no assumption that the optimum has a selected shape. For arbitrary nonnegative gene weights, let `q(A)` be the weight of split/cherry `A`. The optimum UMDC value is

\[
2\sum_j w_j-\max_{A\cap B=\varnothing,\ |A|=|B|=2}\{q(A)+q(B)\}.
\]

Root the maximizing two-cherry tree at its remaining central leaf to obtain a minimizer. Every other candidate minimizes exactly when its underlying pair is also maximal and its proved nonnegative penalty has total weight zero. This condition retains **every finite-data tie**, including zero-weight observations. Under full support, only the maximizing pseudocaterpillars minimize.

Write `P0 = (((a,b),(d,e)),c)` and `P1 = (((a,b),(c,d)),e)`. For the true caterpillar `((((a,b):x,c):y,d):z,e)`, set `X=exp(-x)`, `Y=exp(-y)`, `Z=exp(-z)` and

\[
F=18(1-Y)-3XY+XY^3(2+Z^6).
\]

| True five-taxon law | Complete expected global minimizers |
| --- | --- |
| Pseudocaterpillar `P0`, any positive finite lengths | `P0` uniquely |
| Balanced `(((a,b),c),(d,e))`, any positive finite lengths | `P0` uniquely |
| Caterpillar with `F > 0` | `P0` uniquely |
| Caterpillar with `F < 0` | `P1` uniquely; its unrooted topology is wrong |
| Caterpillar with `F = 0` | Exactly `P0` and `P1` |

The split orderings and polynomial `F` were published for greedy split consensus by [Allman, Degnan and Rhodes (2018)](https://doi.org/10.1007/s11538-017-0363-5). The new result proves the exact UMDC matching/penalty identity and transfers that boundary to the unrestricted rooted UMDC minimizers. The source proof independently checks 86 positive polynomial certificates instead of assuming the desired score ordering.

Consequently, a true five-tip pseudocaterpillar is consistent at every positive finite length assignment. Combined with the all-shape construction above, six is the sharp universal threshold for every shape at every larger taxon count to admit strongly misleading lengths. The **broad all-taxon parameter-classification question remains Partial**.

The exact optimizer returns all minimizers:

```sh
python3 tools/five_minimizers.py --law caterpillar --exponentials 9/10,24/25,1/2
python3 tools/five_minimizers.py --weights 1,0,0,0,0,0,0,0,0,0,0,0,0,0,0
```

The first command uses a point in the published split-greedy region and returns `P1`; its [certificate](examples/five_taxon_wrong_unrooted.json) contains exact rational scores. The second returns all seven zero-cost rootings of the single observed gene tree. Labels `0,1,2,3,4` mean `a,b,c,d,e`, and weights follow the paper's fifteen-gene order.

## Construct a witness

The standard-library command accepts a rooted binary Newick topology with unique leaf labels:

```sh
python3 tools/witness.py --newick '(((a,b),c),((d,e),f));'
```

It returns the five blocks, a wrong root with identical unrooted splits, a sufficient isolation threshold, a lower bound on the expected score advantage, and a positive ultrametric species tree. Existing input lengths are ignored because the program constructs new misleading lengths. The saved [six-taxon example](examples/six_taxon.json) has a balanced core, sufficient stem threshold about `4.76937`, chosen stem length about `5.76937`, and an analytic expected-advantage lower bound approximately `0.17511`. The conservative exact certificate is `103/960`. Decimal lengths and the printed Newick approximate the stated exact length recipe.

## Paper and Lean correspondence

The numbered paper statements expose the same tree, finite-law, recurrence and independence hypotheses as their Lean counterparts. The full biological MSC instantiation is an **unnumbered application**: its holding-time, Markov and quotient-law inputs are explained and cited rather than represented as custom Lean axioms.

| Paper | Main declarations | Module |
| --- | --- | --- |
| Lemma 1 | `Tree.root_rotation_nondecreasing`, `Tree.common_clade_root_clamp` | `RootMovement` |
| Theorem 2 | `Tree.rooted_graft_cost`, `Tree.umdc_graft` | `Grafting` |
| Theorem 3 | `all_shapes_at_least_six_have_bad_core`, `six_tip_core_threshold_sharp` | `Shapes` |
| Proposition 4 | `five_cost_table`, `five_expected_gaps`, `five_gaps_positive`, `five_candidate_rooting`, grafted certificates and exact constants | `Five` |
| Theorem 5 | `Tree.full_umdc_budget` | `Five`, `Budget` |
| Lemma 6 | `collapse_tail_bound`, `mixed_collapse_tail_uniform`, `isolation_union_bound` | `CollapseTail`, `Probability` |
| Theorem 7 | `grafted_expected_advantage`, `finite_mixture_gap` | `Probability` |
| Corollary 8 | `isolation_threshold` | `Probability` |
| Theorem 9 | `sample_umdc_truth_probability_bound` | `Statistics` |
| Theorem 10 | `iid_umdc_eventually_wrong`, `strict_witness_excludes_minimizer` | `Statistics` |
| Lemma 11 | `five_species_complete`, actual all-candidate costs, root placements and split identities | `FiveCompleteness`, `FiveMatching` |
| Theorem 12 | `five_score_decomposition`, `five_minimizer_iff_matching`, `five_full_support_minimizers`, `five_matching_attains_minimum` | `FiveMatching` |
| Theorem 13 | `five_pseudocaterpillar_minimizer`, `five_balanced_minimizer`, `five_caterpillar_minimizers`, `five_boundary_identity` | `FiveParameters`, `FiveClassification` |

All declaration names have namespace `UMDCBias`. There are 44 public comparison targets, listed individually in [targets.json](lean/scripts/targets.json). The independent [Challenge](lean/palomar/UMDCBias/Challenge.lean) imports only Mathlib and copies the canonical definitions verbatim. The [Solution](lean/palomar/UMDCBias/Solution.lean) repeats the target statement types and proves them from the library. Only the Challenge contains intentional `sorry` holes.

## Reproduce the completed checks

From this directory:

```sh
python3 checks/verify.py
python3 checks/five_classification.py
python3 lean/scripts/sync_interfaces.py --check
python3 checks/package.py --check
```

The exact checker uses rational arithmetic and labeled Kingman-history enumeration, not simulation. Its [results](checks/results.json) include all 45 quintet costs, 54 exact quintet MSC laws, 11,700 graft identities with discordant block trees, 19,759 shapes on 6–16 tips, 630 six-taxon gene/shape score budgets, and complete finite-length MSC examples for all six six-taxon shapes. It also records witnesses for all forty shapes on six to eight taxa. Two independent rooting constructions and an LCA-path score calculation check the lineage-count implementation. The follow-up [results](checks/five_classification_results.json) add all 1,680 ordered representatives, all 1,575 rooted-candidate/gene cost cells, 225 split identities, 86 exact positive polynomial identities, 195 full-law optimizer comparisons including the exact boundary, and 65 independent pseudocaterpillar MSC laws.

The [submission archive](submission.zip) has a [SHA-256 digest](submission.zip.sha256) and [file manifest](MANIFEST.sha256). Rebuild with `python3 checks/package.py`. Metadata follows the official v0.4 schema. The project uses the Fischer reference layout, pinned Lean/Mathlib `v4.37.0-rc1`, and its dependency manifest.

Future kernel/comparator verification, **not run here**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/UMDCBias/comparator.json
```

The Palomar project path is `alanzi2017.1-umdc-all-shapes/lean`; the registry metadata is [formalization.yaml](lean/palomar/UMDCBias/formalization.yaml). The package is prepared for submission. No registry submission, Comparator or NanoDa run is claimed.

## Layout

| Path | Contents |
| --- | --- |
| `docs/` | Self-contained paper source and reviewed PDF |
| `lean/UMDCBias/` | Canonical definitions and complete proof drafts |
| `lean/palomar/UMDCBias/` | Independent Challenge/Solution, comparator config and metadata |
| `lean/scripts/` | Interface synchronization, target mapping and future axiom audit |
| `checks/` | Independent exact computations and deterministic packaging |
| `tools/`, `examples/` | Constructive witness command and saved certificate |

Research date: November 29, 2026. License: Apache-2.0.
