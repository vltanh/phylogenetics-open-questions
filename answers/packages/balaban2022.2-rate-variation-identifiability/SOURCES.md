# Literature, source and repository audit

Audit date: 29 November 2026, America/Chicago. This is a targeted primary-source search, not a guarantee of exhaustive novelty.

## Question and literal objective

The selected question is `balaban2022.2` from *Genome-wide alignment-free phylogenetic distance estimation under a no strand-bias model*, Balaban et al. (2022), [DOI 10.1093/bioadv/vbac055](https://doi.org/10.1093/bioadv/vbac055), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC9383262/). Its discussion asks for incorporating site-rate variation into the TK4 formula, following its observation that known-shape Gamma corrections exist for JC.

The primary article's model definition matters: TK4 is the reversible restriction of TK5, with `omega = beta/(alpha+beta) = epsilon/(epsilon+delta)`. Equality of the AT and CG rates alone does not imply reversibility. We use the source's equations for substitution classes; prose/algorithm shorthand that omits the factor two for the four-state classes is not used to alter the population definition.

The four required replacements are AC, AG, AT and CG. We reconstruct **population mismatch probabilities**, not finite raw Jaccards. Scalar iid rate mixtures preserve the reversible strand-symmetric joint matrix. The original k-mer background-match and homology approximations remain upstream.

The official [NSB source](https://github.com/nishatbristy007/NSB) was previously inspected in this session at immutable commit `6e284f897cf48ce3f8abe0729efd3f74bd675489`. Its `jaccard_estimator_jf_free.py` creates the replaced encodings and computes the source distance. Our earlier `balaban2022.6` package addresses replacement-free computation; it does not address the present rate-law or unknown-shape question. No upstream code was copied into this package.

## Direct prior answers and nearby results

| Primary source | What it establishes; effect on this package |
| --- | --- |
| Gu and Li (1996), [*A general additive distance with time-reversibility and rate variation among nucleotide sites*](https://doi.org/10.1073/pnas.93.10.4671); [open article](https://pmc.ncbi.nlm.nih.gov/articles/PMC39337/) | Reversible rate-variable distance correction already predates the NSB question. We explicitly credit this as a prior answer to the known-law part. |
| Waddell and Steel (1997), [DOI 10.1006/mpev.1997.0452](https://doi.org/10.1006/mpev.1997.0452); [author-hosted full PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/ws97.pdf) | Spectral inversion for known rate distributions, including Gamma and more general mixtures. The general inverse-matrix method and the Gamma inverse are not claimed as new. Full PDF read. |
| Gu and Li (1998), [DOI 10.1073/pnas.95.11.5899](https://doi.org/10.1073/pnas.95.11.5899); [full article](https://pmc.ncbi.nlm.nih.gov/articles/PMC34493/) | Reviews stationary/reversible/rate-variable distance estimation and estimation of rate variation; reinforces the prior-art boundary. |
| Wu and Susko (2010), [DOI 10.1016/j.jtbi.2009.12.022](https://doi.org/10.1016/j.jtbi.2009.12.022); [primary abstract](https://pubmed.ncbi.nlm.nih.gov/20043922/) | Pairwise identifiability depends on which parameters are known. The associated [primary thesis](https://www.collectionscanada.gc.ca/obj/thesescanada/vol2/002/NR69867.PDF), §4.3.1/Theorem 4.1, distinguishes known alpha, known rate matrix, and unknown matrix plus alpha with multiple pairwise distributions. The thesis theorem was available through primary-document search extraction; direct PDF retrieval was blocked. It is not treated as a proof of unknown TK4 rates and shape from one pair. |
| Wu and Susko (2009), [*General Heterotachy and Distance Method Adjustments*](https://doi.org/10.1093/molbev/msp184) | PAHA estimates pairwise shape/distance relative to a fixed or globally estimated rate matrix. That assumption differs from the three unknown TK4 scaled rates here. |
| Allman, Ané and Rhodes (2008), [*Identifiability of a Markovian model of molecular evolution with gamma-distributed rates*](https://doi.org/10.1239/aap/1208358894) | Identifiability from tree-pattern information, including triples, is nearby but does not give the present one-pair restricted-model result. |
| Rannala, Zhu and Yang (2012), [*Tail Paradox, Partial Identifiability, and Influential Priors in Bayesian Branch Length Inference*](https://doi.org/10.1093/molbev/msr210) | Explicitly discusses the continuum of JC+Gamma distance/shape combinations for two sequences. Our balanced obstruction is an exact source-specific witness of a known phenomenon. |
| Ardiyansyah, Kosta and Roca-Lacostena (2023), [DOI 10.1007/s00285-023-01895-8](https://doi.org/10.1007/s00285-023-01895-8); [full article](https://pmc.ncbi.nlm.nih.gov/articles/PMC10076417/) | Strand/centrosymmetric block decompositions and embeddability are established tools. We do not claim the complement block diagonalization as new. |
| Penn et al. (2025), [*Bayesian Inference of Phylogenetic Distances: Revisiting the Eigenvalue Approach*](https://doi.org/10.1007/s11538-024-01403-z) | The root reviewer read the full article: its hierarchical model jointly estimates shared substitution parameters and Gamma shape using many pairs. This differs from exact unknown-TK4 one-pair uniqueness. |

The literal known-law question is therefore **answered in literature**. The claimed extension is the exact four-summary reconstruction plus a composition-dependent single-pair unknown-shape theorem, with no fixed substitution matrix, and explicit ambiguity boundaries. No located source stated this TK4 uniqueness theorem. That is a bounded-search finding, not a universal novelty claim.

## Searches and exclusion audit

Both search engines were used, with primary articles, author-hosted PDFs and original code preferred. Queries included `TK4 Gamma`, `TK4 rate variation`, `strand symmetric Gamma identifiable`, `unknown shape pairwise HKY`, `gamma shape two sequences Tamura`, `rate variation pairwise unknown rate matrix`, and the original question wording. We followed the general reversible correction, Wu–Susko identifiability, JC ambiguity and centrosymmetric-embedding references. A 2026 equivariant-mixture identifiability article surfaced, but its tree-mixture setting is different; its PMC full text was behind a verification page and was not used as theorem evidence.

The root audit refreshed **440 remote heads** at main `0960bcc7ac47dc7e28b8be676aaefecac5665507`, searched historical filenames and subjects and **13,060 text blobs**, and ran exact all-state PR queries for `balaban2022.2`, `balaban2022.5` and `rachtman2022.1`. No earlier attempt at these question IDs was found. Existing results for other questions, including the session's `balaban2022.6`, were recognized and excluded from novelty claims. See `checks/repository_audit.json` for recorded hits, scope and queries.

## Nearby candidates deferred for throughput

- `balaban2022.5`: quotient-alphabet MinHash is an immediate application of established resemblance sketches. A useful source-faithful statistical extension would also need the source's intersection/cardinality normalization and downstream domain control. Generic MinHash concentration alone would add little beyond prior art and overlap the already completed `.6` computational package.
- `rachtman2022.1`: the [2022 genome-skimming review](https://pmc.ncbi.nlm.nih.gov/articles/PMC9589918/), DOI [10.1016/j.cels.2022.06.007](https://doi.org/10.1016/j.cels.2022.06.007), asks for convergence rate. An honest theorem needs a joint regime for genome length, coverage/read count and sketch size, as well as the coverage-histogram step. A fixed sketch-size variance floor alone would not finish that problem. No full convergence theorem was established in this pass.
- Older Skmer questions had already been screened: APPLES answers placement (`skmer.1`); MISA partly addresses mixtures and overlaps repository PR #165; coverage, unknown contaminants and unrestricted structural distance lacked a source-faithful tractable closure. Details are recorded in the prior `.6` package and the shared selection audit.

No authors were contacted. No literature theorem is presented as a new invention, and no abstract or search snippet is silently treated as a full proof.
