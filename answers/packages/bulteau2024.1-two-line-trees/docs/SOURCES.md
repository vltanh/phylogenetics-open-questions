# Selection and primary-source audit

Question: `bulteau2024.1`, multiple-tree species-network estimation, original 2024 Open Problem 1.

## Sources read

1. Bulteau and Zhang, JCSS 144 (2024), 103546. DOI: https://doi.org/10.1016/j.jcss.2024.103546 . Accessible full source: https://arxiv.org/pdf/2307.04335 (v4, September 24, 2023). Open Problem 1 is on preprint page 12. Theorem 2 gives the permutation-SCS reduction for line trees sharing a terminal leaf. That known subclass is not claimed as new.
2. Linz, St. John, Semple and Wicke, *Order-dependent dissimilarity measures on phylogenetic trees*, J. Math. Biol. 92 (2026), 53, https://doi.org/10.1007/s00285-026-02373-7 . Current author PDF https://www.math.canterbury.ac.nz/~c.semple/papers/LSSW25.pdf , May 4, 2026. Lemma **2** explicitly states `h = h_tc` for two binary rooted trees; Theorem **3** states the AAF identity. Earlier preprint numbering differs. Its proof provenance credits Baroni et al. (2005) and Humphries–Linz–Semple (2013).
3. Baroni, Grünewald, Moulton and Semple, https://doi.org/10.1007/s00285-005-0315-9 . Primary metadata and current source restatement confirm Theorem 2 and the constructive AAF equivalence.
4. Humphries, Linz and Semple, https://doi.org/10.1007/s11538-013-9874-x . Primary metadata and current source restatement confirm the prior two-tree equality. This paper's principal temporal-network subject is distinct from our unrestricted tree-child optimization.
5. Kelk and Meuwese, *Agreement forests of caterpillar trees: complexity, kernelization and branching*, https://doi.org/10.1016/j.tcs.2024.114608 . Its hardness theorem concerns **unrooted** caterpillars and does not supply the rooted acyclicity hypothesis central here.

## Previously worked questions excluded

The parent checked current repository PR titles/bodies (253 PRs) and earlier multiple-tree work. This ID had no previous package. Existing cophylogeny hardness, MDC inconsistency, displayed-tree DC hardness, folding-gap and 1-nested quadratic reconstruction packages were excluded. The main branch/reference snapshot was `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Novelty limits

Both search engines were used for the original question, two-caterpillar hybridization, the MAST relation, later line-tree work, and the existing two-tree identity. No earlier general formula was found. This is a scoped search, not an exhaustive novelty certificate. The new assertion is the unrestricted two-rooted-caterpillar equality with MAST and the resulting exact algorithm; known MAST/LIS methods and general AAF/network theorems remain credited.

## Exact conventions audited

- Rooted line trees, identical taxon sets, one occurrence per taxon.
- Final two leaves unordered; arbitrary disjoint terminal cherries allowed.
- Closed connecting spans end at the **greatest leaf's parent**, not the second greatest leaf.
- Root marker may be a singleton; deleting it loses at most one retained leaf.
- Source TCN indegree may exceed two. Binary-refinement and optimum sandwich extend the binary two-tree equality to that model.
- No temporal, unrooted, missing-taxon, nonbinary-input or multi-labelled claim.
