# Source and novelty review

Screened on 29 November 2026 for question `misfits.1`, family **Alignment quality**, kind **theoretical**. The repository catalogue listed this question as open at the time of screening. The coordinator screened all 113 then-current remote refs and found no directory for this question; a separate search of those refs for `misfits` and `psar` also returned no prior package. Existing fixed-root parsimony and group-theoretic results are credited below.

| Primary source | Checked content | Role here |
|---|---|---|
| [Nguyen, Klaere and von Haeseler (2011)](https://doi.org/10.1093/molbev/msq180) | Methods steps 4–5; Discussion p. 150; text on having enough underrepresented destination patterns | The literal root-search question, zero-state Fitch correction, and transportation matching. The code supports both balanced counts and destination capacities. |
| [Fischer, Klaere, Nguyen and von Haeseler (2012)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3558369/) | Definitions, Algorithm 1, Theorem 1 and proof | Proves the established OSM-to-parsimony interpretation. Its root has outdegree one, so the stem is retained. This is not claimed as a new result. |
| [Fitch (1971)](https://doi.org/10.1093/sysbio/20.4.406) | Primary article metadata and algorithm scope | Established minimum-change algorithm. The draft reproves its boundary-response property against concrete ancestral assignments. |
| [Munkres (1957)](https://doi.org/10.1137/0105003) | Primary article and opening description of assignment/transportation algorithms | Established transportation optimization. The implementation uses a standard residual shortest-path primitive and verifies its output by exact dual certificates. |

Targeted searches used combinations of `MISFITS`, `root`, `rooting`, `search`, `minimum extra substitutions`, and the 2012 title. They found the original root-search proposal and fixed-root group-theoretic follow-up. No matching root-search implementation was located. This is a bounded literature screen, not an exhaustive novelty or priority determination.

## Model choices that matter

- A candidate is an edge root of a binary unrooted tree, with the source's degree-one stem and prescribed zero state. The ordinary fixed-crown-state problem without a stem is different.
- Pairwise root minima cannot be added as if every pair could choose an independent biological root. The transportation matching is reoptimized for each common root.
- If a transformed character contains no zero leaf, its best root cost is unrooted parsimony plus one. The lower bound uses this correction.
- Original pattern matching can leave destination slots unused. The optional capacity mode fills them with a synthetic zero-cost source; this row represents all-zero transformed characters, not an invented DNA source sequence.
- Counts and the tree are fixed optimization inputs. The package does not change the likelihood fit or claim that an optimal score root is biologically correct.

## Research checkpoint

The finite all-root optimization/implementation direction has been implemented and its finite mathematical claims checked in Lean. No fallback question was developed. Strongly polynomial capacity-solver engineering, sharing transportation work between adjacent roots, integration into the historical MISFITS executable, statistical calibration after root minimization, and biological performance remain outside this package. None is needed for the stated exact optimization result.
