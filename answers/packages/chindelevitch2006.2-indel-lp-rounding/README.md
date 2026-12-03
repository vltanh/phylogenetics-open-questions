# Indel-parsimony rounding from the original Boolean formulation

Answer to `chindelevitch2006.2`. The intended linear relaxation gives deterministic approximation bounds relative to its fractional value. For unit costs and symmetric opening-only costs, the factor is $2H_D$, where $D$ counts zero leaf entries in columns with some present leaf. The factor is $(2+\sqrt L)H_D$ for symmetric affine costs and $L$ for arbitrary nonnegative edge-specific asymmetric affine costs, where $L$ is the alignment width. A three-leaf example has integral optimum $4$ and a feasible fractional solution of value $7/2$. All-ones separators allow the additive gap to grow.

The [paper](docs/paper.pdf) and [TeX source](docs/paper.tex) give the algorithms and proof. The first algorithm thresholds the vertex data. The second purchases complete intervals between compulsory anchors, or individual sites, using weighted greedy set cover.

## Source comparison

Chindelevitch, Li, Blais and Blanchette define the cost per direction between anchors in §3, Definitions 2–4. Section 6, Table 1 and the objective display give the program. Section 7 describes a fixing heuristic and asks for a guarantee in §10. The author-posted revision p. 10 prints one upper bound on the memory indicator and two upper bounds on the start indicator inconsistent with its Boolean column. With the sentinel initialization the literal printed rows make any heterogeneous input infeasible. The theorem applies to the Boolean-clause translation, which keeps the source objective, boundary initialization and variable semantics. The final publisher typesetting and original solver implementation were unavailable. [Journal citation](https://doi.org/10.1142/S0219720006002168) · [Author-posted full paper](https://www.researchgate.net/profile/Leonid-Chindelevitch/publication/6829384_ON_THE_INFERENCE_OF_PARSIMONIOUS_INDEL_EVOLUTIONARY_SCENARIOS/links/55fedc3b08aeba1d9f821e4b/ON-THE-INFERENCE-OF-PARSIMONIOUS-INDEL-EVOLUTIONARY-SCENARIOS.pdf)

Chvátal supplies the weighted set-cover rounding. The reduction from the specified indel LP to its cover instance is the new step. The prior exact algorithm of Moutet, Rivals and Pardi uses the same event-counting convention but forbids insertions. Their theorem does not give a guarantee for this LP. [Chvátal](https://doi.org/10.1287/moor.4.3.233) · [Moutet, Rivals and Pardi, Definitions 4–6 and Theorem 1](https://doi.org/10.1371/journal.pcbi.1012585)

Tule et al. use a different partial-order graph MIP. Their §2.1, constraints (5)–(8), count a change from 01 to 10 or vice versa as another opening, whereas the source here opens each direction at most once in an anchor interval. This alternative model does not answer the original LP question. [Tule et al.](https://doi.org/10.1093/bioinformatics/btae254)

The repository and open and closed PRs were searched on 3 December 2026 by stable ID, title and authors. PR 1289 concerns the separate binary-complexity question. Searches of primary literature for indel parsimony, LP integrality gaps and approximation found no result supplying these bounds for the Boolean relaxation. The optimal worst-case factor and the performance of the specific fixing heuristic in §7 remain open here. [PR 1289](https://github.com/vltanh/phylogenetics-open-questions/pull/1289)

## Reproduce

Run `python3 checks/verify.py`. The Python reference implements the two rounding algorithms. Exact-rational checks compare both procedures against valid LP assignments over 90 sampled inputs and verify the strict gap certificate by enumeration of all eight integral choices.

The [Lean draft](lean/IndelRounding/Main.lean) has eight unfinished theorem bodies, covering infeasibility of the literal rows, the local bound, the three approximation inequalities, existence of the star data, and the one-copy and repeated gap. The statements concern mathematical guarantees. The polynomial-time implementations and their cost analyses are in the manuscript and Python reference. Lean compilation and Palomar Comparator were deferred. The [standalone Palomar archive](submission/palomar-submission.tar.gz) contains the pinned project.

Chindelevitch, Li, Blais and Blanchette posed the question and gave the formulation. The-Anh Vu-Le directed this catalogue investigation. OpenAI Codex derived the rounding arguments, certificate and source audit and drafted the manuscript and Lean targets.
