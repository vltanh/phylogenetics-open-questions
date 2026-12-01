# Selection and literature audit

Audit date: 29 November 2026. Catalogue question: **`zhang2011.3`**, “Other summary methods,” theoretical, 2011. The source asks for efficient algorithms for “parametric species tree inference under the deep coalescence model,” with gene-duplication cost as the comparison. Its reference to Stege's parameterized work supports interpreting the parameter as the total reconciliation cost.

## Repository exclusions before selection

The shared checkout included all remote branches. Screening used current and historical file paths, branch contents, research ledgers, and 67 relevant all-state pull-request bodies. A question was excluded if it had been attempted or parked, even without a finished result directory.

| Candidate | Observed prior work or reason to defer |
| --- | --- |
| `than2009.1` | Previously approached through cherry/branch-length calibration. Excluded. |
| `than2011.1` | Previously approached through anomaly certificates. Excluded. |
| `than2013.4` | Existing normalized-MDC work. Excluded. |
| `gorecki2012-deep.1` | Unrooted reconciliation work in [PR 25](https://github.com/vltanh/phylogenetics-open-questions/pull/25). Excluded. |
| `gorecki2012-deep.2` | Gene-tree correction work in [PR 47](https://github.com/vltanh/phylogenetics-open-questions/pull/47). Excluded. |
| `zhang2011.1`, `yu2011.1` | Same-leaf-set MDC hardness was explicitly attempted and parked in earlier ILS ledgers and PRs 25/47. Excluded despite no completed hardness proof. |
| `zhang2011.2` | Approximation discussion already appeared in the earlier research ledger. Excluded as a separate question. The related published result is credited only as background here. |
| `bayzid2012.2` | Incomplete iGTP objective was screened and parked in PR 47 after locating relevant published algebra. Excluded. |
| `gorecki2012-deep.3` | Published local-search work and possible overlap with [PR 270](https://github.com/vltanh/phylogenetics-open-questions/pull/270), covering common-tree/all-root optimization. Deferred. |
| `bayzid2012.5` | Broad comparative statistical explanation; no equally direct general theorem emerged during screening. Deferred. |
| **`zhang2011.3`** | No prior attempted question directory, history entry, research-ledger attempt or relevant PR body was located. Selected. |

This is an audit of the available repository history and returned all-state PR data, not an assertion that every unpublished external attempt is discoverable. The shared catalogue is not edited in this directory.

## Primary sources inspected

1. **Zhang (2011)**, *From Gene Trees to Species Trees II: Species Tree Inference by Minimizing Deep Coalescence Events*. [Final DOI](https://doi.org/10.1109/TCBB.2011.83); [author preprint](https://arxiv.org/pdf/1003.1204). The conclusion poses the parameterized question. Crucially, p. 5 of the preprint defines an incomplete gene's score using the species tree restricted to that gene's labels. The positive result here assumes complete singly labelled inputs throughout.
2. **Lin, Burleigh and Eulenstein (2012)**, *Consensus properties for the deep coalescence problem and their application for scalable tree search*. [Primary full article](https://link.springer.com/article/10.1186/1471-2105-13-S10-S12). Theorem 1 says every optimum contains the common clusters; Theorem 2 and its decomposition discussion permit independent optimization of consensus factors and reconstruction of all optima. These are published theorems, not claimed contributions. Their path-sum and the extra-lineage score differ by a common-leaf-count constant, so the optimizer statement transfers. Our gluing identities use literal extra-lineage scores and therefore preserve the score itself.
3. **Byrka, Guillemot and Jansson (2010)**, *New results on optimizing rooted triplets consistency*, Discrete Applied Mathematics 158:1136–1147. [DOI](https://doi.org/10.1016/j.dam.2010.03.004); [primary author PDF](https://dflund.se/~jj/Publications/MaxRTC6_DAM_2010.pdf). Corollary 4 establishes W[2]-hardness of MINRTI parameterized by the number of inconsistent rooted triplets. Section 7 also establishes logarithmic inapproximability. The binary-output convention is explicit in the paper.
4. **Bansal and Shamir (2011)**, *A Note on the Fixed Parameter Tractability of the Gene-Duplication Problem*, IEEE/ACM TCBB 8(3):848–850. [DOI](https://doi.org/10.1109/TCBB.2010.74); [primary author PDF](https://compbio.engr.uconn.edu/wp-content/uploads/sites/2447/2018/05/GD_FPT_TCBB2010.pdf). This refutes Stege's claimed gene-duplication FPT algorithm and transfers MINRTI hardness to that problem. It corrects the comparison motivating Zhang's question; it is not a proof about our complete-taxon MDC regime.
5. **Than and Nakhleh (2009)**, *Species tree inference by minimizing deep coalescences*. [Primary article](https://doi.org/10.1371/journal.pcbi.1000501). Background for the MDC criterion and exact optimization formulations.

Searches combined the source titles and authors with `fixed parameter`, `parameterized`, `kernel`, `deep coalescence`, `MDC`, `consensus`, `Pareto`, `MINRTI`, and `gene duplication`. Citation and full-text checks focused on the original parameterized question, the consensus theorem, and whether an existing FPT/kernel theorem already settled the complete case. No publication containing the stated total-budget kernel was located. This bounded screen does not certify novelty; specialist priority review remains necessary.

## Known negative answer for the general incomplete convention

Under Zhang's explicit induced-subtree convention, a rooted three-taxon gene scores **0** if the species restriction displays it and **1** otherwise. Therefore a collection of rooted triplets is an MDC profile with exactly the MINRTI objective and the same parameter. Byrka–Guillemot–Jansson's published W[2]-hardness transfers by the identity reduction. A general FPT algorithm in this convention would imply FPT = W[2]. This is an elementary consequence of published results and is explicitly credited, not claimed as new. `triplet_dc_table` records the literal `(0,1,1)` calculation; Lean does not formalize the complexity-theoretic reduction.

The convention matters: on an unreduced species tree, two gene lineages may persist over several edges with missing side taxa, so a triplet need not have cost at most one. No hardness transfer for that different scoring convention is asserted here.

## Why the complete case was tackled first

The selected question is 15 years old and asks directly for an algorithm. The published consensus theorem supplies a strong structural starting point. The new budget argument bounds the entire unresolved part rather than requiring bounded taxon count, bounded locus count or a fixed topology as an extra parameter. It gives a single reduced MDC instance, exact optimum preservation, original-tree witnesses, all-optimum reconstruction, a practical exact subset solver, and a sharp family for the retained-factor size bound.

The claimed contribution is a polynomial-time complete-input kernel with at most `3k` taxa and `k` loci, `O(k²)` vertices, and an algorithm with parameter dependence `O(k³ 2^k + 3^k)` arithmetic operations. The result is **Partial** relative to the catalogue's broad wording. Multi-copy inputs and restricted incomplete-coverage classes are not settled; the unrestricted incomplete induced-subtree case has the credited negative barrier above.

## Verification and remaining boundaries

The numerical audit in `checks/results.json` includes independent literal LCA-edge scores, exhaustive small-profile optima, all consensus-factor lifts, nested factors, reduced-instance inverse lifts, and the budget branches. The final run passed. The Lean implementation and standalone Solution contain no intentional holes or custom axioms; the separate Challenge intentionally leaves theorem proofs open. All 46 theorem targets and 26 model definitions are synchronized by a source-generation check.

Lean is **source-reviewed and uncompiled**. Published Pareto, graph-to-consensus construction, nested quotient/assembly bijections, Python refinement and runtime accounting are explicit boundaries in `COVERAGE.md`. No completed Lean kernel check, actual axiom extraction, Comparator/NanoDa run or external Palomar submission is claimed.
