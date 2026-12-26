# Proof correspondence

The [manuscript](paper.pdf) and [TeX](paper.tex) use calendar ages increasing backwards. The statements live in [HybridCutoff.Main](../lean/HybridCutoff/Main.lean). The library exposes definitions under `HybridCutoff` and proofs under `HybridCutoffProof`. The [Challenge](../lean/palomar/HybridCutoff/Challenge.lean) imports the definition modules. The [Solution](../lean/palomar/HybridCutoff/Solution.lean) calls the corresponding library theorems in the `HybridCutoffChallenge` signatures.

| TeX label | Lean targets | Mathematical interface |
| --- | --- | --- |
| `lem:route` | `route_cutoff` | Positive finite mixtures of nonnegative conditional functions with prescribed first support points. |
| `thm:decode` | `exact_decode`, `tolerant_decode` | Valid directed path lists, extremal graphs, shortcut adjacency and preservation under separated scaled cutoffs. |
| `thm:ratios` | `rate_ratio_identifiability`, `rate_ratio_integrable` | Independence of each latent time from its model's multiplier, positive endpoints and a finite exponential moment or finite first moment. The latter target uses local agreement of observed log characteristic functions. |
| `thm:finite` | `trimmed_bound`, `sample_bound` | Deterministic trimming via counts, then independent locus matrices with specified endpoint probabilities, simultaneous estimation and orientation. |
| `lem:pool` | `coupled_time`, `parental_pool` | Strict mean comparison for an ordered coupling under a common strictly increasing score. Pooling of the early cherry and exchangeable conditional rows. |
| `thm:triplet` | `triplet_recovery` | Given parental geometry, contrast separation and a passing witness in a family of baseline tests, reports equal the singleton hybrid. |
| `thm:scan` | `scan_recovery` | Swapping each position to zero identifies informative triples, their unique hybrid and the union of downward components. |
| `thm:order` | `order_recovery` | The observed older-to-younger relation equals same-side strict age order for all pairs. |
| `thm:sample` | `triplet_sample`, `scan_sample` | Hoeffding and union bounds, bounded row errors and adversarially chosen replacements. The complete scan bound controls hybrid, root-side and all ancestry comparisons simultaneously. |

## Interfaces and assumptions

[Defs](../lean/HybridCutoff/Defs.lean) uses `Fin d` labels. A `Valid` cycle lists the two path interiors from the source and a possible root-side label. The endpoint targets require both interiors nonempty in the absence of a root-side label. The supplied cyclic order for the endpoint decoder is the canonical list in the proof. The path lists are unordered with respect to each other, so reversing the orientation swaps them. The graph test uses cyclic neighbors only for the final shortcut ambiguity. [RateBase](../lean/HybridCutoff/RateBase.lean) and [Rate](../lean/HybridCutoff/Rate.lean) use analytic continuation in a strip and equality in law of independent sums of log times. No moment of the multiplier appears.

[TripletDefs](../lean/HybridCutoff/TripletDefs.lean) indexes a row by the position excluded by the nearest pair. The false row is the cherry probability and the true row is its score-weighted moment. The parental parameters `a,b` are the excess masses. `u,v` are conditional expected final scores given early coalescence. [ScanDefs](../lean/HybridCutoff/ScanDefs.lean) specifies the location of informative triples and either equal means with both excluded labels ordinary or strictly increasing means with the later route excluding the hybrid. [OrderDefs](../lean/HybridCutoff/OrderDefs.lean) adds the same-path age condition and the opposite-path condition. These are population inputs. The complete scan uses `attachments`, which requires at least four labels and a disjoint exhaustive assignment to the paths, hybrid and optional root-side component. A suppressed root can directly parent the hybrid. The tested names must cover every downward triple. A known root-side component can be omitted. The observable test itself uses only indexed rows and the tolerance.

The sample targets require independent measurable ideal arrays with the stated entry means or near-endpoint probabilities. Pair and triple scores within each locus may be dependent. Probability bounds use the underlying measure on sets and allow nonmeasurable replacement rules by domination. The triple bound assumes bounded measured and ideal scores. It does not derive a tolerance from gene-tree estimation.

The manuscript derives the route inputs, exchangeability and the coupling from the Kingman population model. Other manuscript deductions include the gene distance interpretation, variance example, normal-network reconstruction via Bordewich et al., sorting the recovered relation, applying it on a rooted skeleton, consistency and computational cost. The [simulation](../checks/check_triples.py) is independent evidence. Neither its floating-point arithmetic nor the underlying genealogy simulator is verified in Lean.

## Reproduction

From the package directory run the following commands with the pinned Lean toolchain and dependencies.

```sh
python -B checks/sync_palomar.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The generator synchronizes the Challenge, Solution, [Comparator target list](../lean/palomar/HybridCutoff/comparator.json) and audit references from Main. The intentional Challenge placeholders serve as the specification. [Audit](../lean/scripts/Audit.lean) collects the axioms of every library and Solution declaration, including private auxiliaries, and rejects anything outside `propext`, `Classical.choice` and `Quot.sound`. It writes the target labels to `.lake/route_deps.tsv`. The local Comparator replay accepted the Solution under the Lean default kernel, NanoDa and verified con-ron.
