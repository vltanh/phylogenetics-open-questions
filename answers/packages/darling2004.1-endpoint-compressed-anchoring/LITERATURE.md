# Source and prior-art audit

Checked on November 29, 2026. Targeted searches used the exact catalogue phrase, Mauve, maximal strip recovery, weighted variants, endpoint compression, prestrips, and interval packing. This is not exhaustive publication-priority certification.

| Source | Verified relevance | Treatment here |
|---|---|---|
| [Darling et al., 2004](https://doi.org/10.1101/gr.2289704), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC442156/) | Anchor selection follows overlap trimming and removes anchors absent from any genome. LCB weights sum anchor lengths; the threshold is nonnegative. The proposed maximum-weight selection is approximated by greedy breakpoint elimination. | Original question and exact preprocessing scope. No claim about automatic anchor discovery or subset anchors. |
| [Wang–Zhu, 2010](https://doi.org/10.1089/cmb.2009.0084), [author manuscript](https://www.cs.montana.edu/bhz/doc/jcb09.pdf) | MSR and variants have NP-completeness, approximation, and parameterized algorithms. A published erratum exists. | Existing hardness and FPT results are not reproved or presented as new. No running-time constant from the preprint is relied on. |
| [Jiang, arXiv:0912.4935v4](https://arxiv.org/abs/0912.4935), Sections 1 and 7 | Signed strip model; prior interval-box construction with longest common subsequences; polynomial candidate reduction using strips of lengths two and three for minimum-length-two MSR. | Establishes substantial prior art. Proposed contribution is a quadratic family, optimum-preserving for arbitrary score/threshold instances, obtained by dominance at fixed endpoints. |
| [Bulteau–Fertin–Rusu, 2013](https://doi.org/10.1016/j.jda.2012.12.006); [Bulteau dissertation](https://igm.univ-mlv.fr/~bulteau/pdf/these.pdf), Chapter 5 | Prestrip-to-weighted-multiple-interval packing, including geometric endpoint intervals and gap-constrained variants. | The generic interval-packing reduction is explicitly credited. Gap constraints are not a claimed extension here. |
| [Bar-Yehuda et al., 2006](https://doi.org/10.1137/S0097539703437843) | Maximum-weight nonconflicting split intervals have a `2G` approximation when each job has at most `G` segments. | External algorithm transfers through our exact reduction for eligible nonnegative candidate weights. Its analysis is not a new or separately Lean-formalized result. |

## What may be new, and what is not

The proposed contribution for review is one maximum-weight chain per feasible pair of endpoint identities. Arbitrarily many chains in that endpoint class have exactly the same hull conflicts. Choosing the best one preserves the unrestricted optimum; there are only quadratically many classes. The same family applies to all thresholds and includes heavy singletons and signed rational anchor scores.

Finite maximization, longest paths in a DAG, interval clique constraints, branch and bound, weighted interval scheduling, and the generic MSR-to-interval-packing framework are established methods. The manuscript makes no novelty claim for them in isolation. No matching arbitrary-threshold quadratic endpoint theorem was found in the checked sources; wider literature review is still warranted.

Repository history and recent PRs were screened by the coordinating agent before this question was assigned. No earlier Darling question directory or PR was found. See `RESEARCH_SELECTION.md` for the batch exclusions.
