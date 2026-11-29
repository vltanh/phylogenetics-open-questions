# Paper-to-Lean correspondence

The ten numbered mathematical results in `docs/paper.tex` correspond to **27 independent targets** in `checks/targets.json`. All library names below are in namespace `MSTCertificates`. Targets are in `MSTCertificatesChallenge`; target names agree with source names except `Tree.open_walk`, whose target is `tree_open_walk`.

| Paper statement | Library declarations | Scope of the corresponding statement |
|---|---|---|
| Theorem 1: endpoint traversal | `Tree.open_walk` | For any two occurring labels, constructs a covering walk whose cost plus their distance is at most twice the actual tree cost. |
| Theorem 2: MST–diameter certificate | `mst_endpoint_bound`, `mst_diameter_bound` | Bounds every ambient labelled tree spanning the terminal set; an optimum need not exist. |
| Corollary 3: ratios and exactness | `mst_star_upper`, `certified_ratio`, `ratio_improves_prior`, `ratio_strict_iff`, `mst_is_optimal_of_diameter` | Proves the terminal-star comparison, positive-denominator ratio, comparison with `2(k-1)/k`, exact strictness criterion, and optimality when `M=D`. |
| Theorem 4: endpoint lower bounds | `endpoint_path_certificate` | Applies any lower bound on terminal-only covering walks with prescribed endpoints; it does not assume a Hamiltonian-path LP is valid. |
| Theorem 5: extremal stars | `star_distance_law`, `sharp_star_diameter`, `sharp_star_mst`, `sharp_star_optimum` | Proves the pseudometric law and exact diameter, MST, and attained ambient optimum for real `0 <= a <= b`, with `m>0` for the MST and optimum. |
| Theorem 6: best dependence on `k,M,D` | `sharp_parameters` | Constructs an attaining star for every `m>0` and `0 <= D <= M <= (m+1)D`. The terminal count is `m+2`; the pointwise impossibility of a larger universal bound follows from this witness. |
| Lemma 7: noninjective isometric images | `mst_isometric_image`, `diameter_isometric_image` | Preserves MST and diameter values even when zero-distance labels have the same image. |
| Theorem 8: actual string extremizers | `edit_distance_law`, `editNat_empty`, `homopolymer_distance`, `homopolymer_isometry`, `homopolymer_mst`, `homopolymer_diameter`, `homopolymer_optimum` | Starts from literal insertion/deletion scripts; transfers exact values to the actual observed string set; minimizes over all ancestral strings. |
| Theorem 9: residual-cut certificate | `split_certificate_bound`, `split_diameter_certificate` | Proves both the endpoint formula and `sum(weights)+(residual MST+maximum residual)/2`. The residual need not be metric. |
| Corollary 10: decompositions and realizability | `exact_cut_lower_bound`, `exact_cut_realization` | Exact terminal cut decomposition yields a lower bound. An actual ambient tree attaining it is an explicit extra premise for optimality. |

## Definitions and independence

`Defs.lean` supplies the metric law, finite labelled trees and routes, MST/diameter/Steiner predicates, the extremal family, cut admissibility, and certificate formulas. `EditDefs.lean` supplies literal insertion/deletion scripts, elementary script connectivity, minimum edit distance, and homopolymer encoding.

The independent Challenge imports only `Mathlib` and reproduces these shared definitions. It contains 27 intentional theorem placeholders. It does not import target proofs. Solution also imports only `Mathlib`, replays the complete library sources in their original namespace, then proves the same target statements. Thus copied structures are used consistently within each standalone environment; no theorem is applied to an unrelated copy of a structure.

`lean/scripts/sync_submission.py --check` compares generated files with the shared definitions and complete proof replay, checks the target list and source signatures, and rejects proof-hole or new-axiom declaration tokens in the library and Solution. This is a text consistency check, not a Lean parser or kernel checker. `lean/scripts/Audit.lean` is a supplied future axiom-audit entry point; its presence does not mean it has been executed.

## Exact modelling boundaries

The tree datatype represents arbitrary finite labelled trees through singleton and graft constructors. The ordinary graph-MST equivalence is explained in the paper; a separate graph implementation is not formalized. The lower bounds themselves quantify over the actual tree datatype rather than over assumed traversal certificates.

Theorem 6 permits distinct zero-distance abstract labels. Theorem 8 permits their string images to coincide; `m+2` then counts source occurrences rather than distinct image strings. The string alphabet is `Fin m` plus two additional symbols. Edits cost one per insertion or deletion, so a substitution costs two.

`IsDiameter` records a maximum attained on terminal pairs. Using it for the residual in Theorem 9 does not impose a triangle inequality: the only metric-law hypothesis there concerns the original distance. Cut domination is required on terminal pairs only.

The LP formulation, separation-to-polynomial-time implication, rational implementation, graph-representation equivalence, and common-denominator scaling of rational examples are paper arguments outside the numbered Lean targets. Their scope is identified in the manuscript and [VERIFICATION.md](VERIFICATION.md). No Lean compilation, kernel validation, Comparator run, or NanoDa acceptance has occurred.
