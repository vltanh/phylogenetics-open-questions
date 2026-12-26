# Source and selection record

## Catalogue question

- ID: `corpet1988.1`; hub: alignment; family: heuristic alignment; year: 1988.
- Question: mathematical convergence of the repeated profile-alignment / hierarchical-clustering process.
- Source: Florence Corpet, *Multiple sequence alignment with hierarchical clustering*, Nucleic Acids Research 16(22), 10881–10890, [DOI](https://doi.org/10.1093/nar/16.22.10881).
- The catalogue was read from repository main at commit `0960bcc`.

## Primary-source audit

The full publisher PDF was retrieved through the web search service on 2026-11-29. Relevant locations:

| Pages | Checked definition |
| --- | --- |
| 10882–10883 | Positive-shifted substitution scores; fixed gap-opening cost; `S/M` recurrences; free terminal gaps. |
| 10883 | Profile column score averages over all `p*q` row pairs, including zero contributions from gaps. |
| 10884 | Size-weighted average linkage using unnormalized pairwise scores. |
| 10884 and 10888 | Recompute pairwise scores from the MSA, rebuild the tree, realign if the tree differs. |
| 10889 | Convergence observed in examples but not proved. |

The algorithm has no monotone-score acceptance rule. The manuscript explicitly preserves this distinction. It uses exact pairwise initialization, whereas the historical implementation starts from FASTP scores. No historical or current executable behavior is claimed.

For arbitrary induced projections, this package counts separate internal gap runs in each row after removing double-gap columns. The witness projections agree with the literal matched-cell path convention; independent evaluation checked this point. The formal path enumeration is a direct recursive definition of the source's admissible matched-cell language. The initial pair `(0,1)` of the robust witness has two optimal tracebacks, with the same feature vector. The progressive paths on its cycle are unique.

## Literature screen

Searches included Corpet/MULTALIN with “convergence,” “cycle,” “cycling,” and “counterexample”; the original source and later descriptions consistently describe the repeated tree/alignment procedure. No explicit strict witness was found in those searches. This does not establish exhaustive novelty or publication priority. No author was contacted.

## Throughput and alternatives

Existing repository branches `research/alignment-theory-20261129` and `research/alignment-estimation-20261129`, and the alignment-related PR summaries supplied by the coordinating agent, were screened. Corpet's question was distinct from those packages.

Other screened early questions included `hogeweg1984.1` (different ancestral-profile rule), `gotoh1993.2` (subsequent generalized-profile and hardness literature already addresses the basic direction), and `darling2004.1` (noncollinear anchoring requires a separate combinatorial model). They were not claimed solved or included as additional packages.

The initial six-row cycle involved ties and was replaced by the four-row strict witness. A second search specialized to uniform residue scoring and found the second four-row counterexample. Searches ended once the strict witnesses and complete exact certificates were available. Search absence is not used as evidence for any theorem.
