# Compatible rooted-triplet compression is a cut problem

**Question:** `jansson2023.2`, the complexity of `q`-MAXRTC when every input triplet is compatible with one tree. The source is Jansson, Mampentzidis and Sandhya, [*Building a small and informative phylogenetic supertree* (2023), Section 6](https://doi.org/10.1016/j.ic.2023.105082).

**Result:** an explicit reduction settles hardness for every fixed `q ≥ 2`. The root is included in `q`. From a simple graph `G=(V,E)`, with `n=|V|`, introduce two taxa `a_v,b_v` per vertex and the two triplets

\[
a_u b_u\mid a_v,\qquad a_v b_v\mid a_u
\]

for every edge `{u,v}`. All `2|E|` triplets are distinct and compatible with the same root-of-cherries tree.

| Internal vertices | Exact optimum on the constructed input |
| --- | --- |
| `q=1` | `0` |
| `q=2`, `n≥2` | `MAXCUT(G)` |
| `q=k+1`, `2≤k≤n` | `2·MAX k-CUT(G)` |

The decision problem is therefore NP-complete and the optimization problem APX-hard for every fixed `q≥2`, using the classical source cut hardness theorems. A consistency witness of height two is available with the input. For `q=2,3`, cubic source graphs give hardness with **at most six occurrences of each taxon** and linearly many triplets. This is an unbounded family, not a fixed-size enumeration result.

The finite identities use the explicit ambient leaf set `{a_v,b_v : v∈V}`. Hardness uses source graphs without isolated vertices, so every leaf occurs in an input triplet and this agrees with the source problem's convention that the taxon set is the union of input labels. The root is counted among the internal vertices throughout.

## Why the reverse direction works

A two-internal-vertex tree has one proper cluster. Whether `a_v` belongs to it defines a cut, and the two triplets for any edge contribute at most its cut indicator.

For `q=k+1≥3`, assign vertex `v` to the lowest common ancestor of `a_v,b_v`. A displayed triplet forces its private pair's ancestor to be nonroot and different from its neighbor's ancestor. There are `k` nonroot internal vertices. Recolor every root-assigned graph vertex to either of two nonroot colors. The sum of the two cut values is at least the original triplet score. The better cut therefore recovers at least half the score. This applies to **every legal tree, including trees that split private pairs**.

Conversely, fill unused colors by splitting color classes, then use one child star per color. This proves **exactly** `q` internal vertices and gives two displayed triplets per crossing edge. The `q=2` construction uses a single proper cluster and gives one per crossing edge.

## Draft and formal status

The manuscript is [docs/paper.pdf](docs/paper.pdf), with source [docs/paper.tex](docs/paper.tex). The draft Lean proofs are in [lean/CompatibleCuts](lean/CompatibleCuts), pinned to Lean/Mathlib `v4.37.0-rc1`. The parent research agent independently reviewed the mathematics and the source against the manuscript, and visually checked the rendered paper.

**Lean was not compiled. Comparator and NanoDa were not run.** The user explicitly waived compilation. The library and Solution contain complete proof-source drafts with no `sorry`, `admit`, or added axioms. This is source review, not kernel verification; compilation can still reveal elaboration or API errors. There has been no independent human review, publication-priority confirmation, or Palomar submission.

Trees are defined by their full internal cluster hierarchies: the root cluster is the entire taxon set, every cluster has size at least two, and clusters are nested or disjoint. This is the standard exact representation of rooted phylogenetic trees, with leaf singletons implicit. The code constructs the least containing cluster for every private pair and proves the needed ancestor properties; it does not assume an LCA oracle or the reduction conclusion. The standard graph/hierarchy representation theorem is cited background, not separately mechanized here.

Classical MAXCUT/MAX `k`-CUT complexity theorems, the definition of complexity classes, and encoding/running-time analyses also remain external to Lean. The new finite reduction identities and arbitrary-tree witness extraction are the formal draft's content. The literal input set objective is connected to the edge-indexed score by `inputScore_eq_score`.

## Paper-to-Lean map

| Paper | Main declarations |
| --- | --- |
| Theorem 1 | `one_node_optimum`, `two_node_optimum`, `many_node_optimum`, `two_node_threshold`, `many_node_threshold` |
| Proposition 2 | `inputTriplets_card`, `inputScore_eq_score`, `compatible_input`, `occurrences_exact`, `bounded_occurrences` |
| Lemma 3 | `exists_surjective_refinement`, `cutScore_mono_refinement` |
| Lemma 4 | `two_node_extract`, `two_node_construct` |
| Lemma 5 | `pair_minimum_exists`, `displayed_pair_separates` |
| Lemma 6 | `root_recolor_inequality`, `many_node_extract`, `many_node_construct` |

All declarations are in namespace `CompatibleCuts`. The Palomar Solution states 15 corresponding independent targets in namespace `CompatibleCutsChallenge`.

## Independent checks

`checks/verify.py` generates literal unordered rooted trees by recursive set partitions and evaluates triplets using child paths. It then compares complete optimum values with separately enumerated graph colorings.

- **65,882** literal rooted trees checked.
- **389,749** edge/extraction checks passed.
- **220** exact graph/parameter optima checked, covering every simple graph on 2–4 vertices and every eligible `q∈{2,3,4}`.
- Distinct-triplet counts, the explicit consistency witness, and exact taxon occurrence formulas were checked on each graph.

These are finite error-detection checks. The Lean source and manuscript supply the proposed unbounded proofs. Results are recorded in [checks/verification.json](checks/verification.json).

```sh
python checks/verify.py --report checks/verification.json
python lean/scripts/check_package.py

# Pending formal verification in an environment with Lean:
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/CompatibleCuts/comparator.json
```

## Palomar package

The project path is `jansson2023.2-consistent-triplet-hardness/lean`.

- [Challenge.lean](lean/palomar/CompatibleCuts/Challenge.lean) imports only Mathlib and contains independent copies of the theorem-free definitions.
- [Solution.lean](lean/palomar/CompatibleCuts/Solution.lean) has exactly the same definitions and statement headers and supplies proof terms from the library.
- [comparator.json](lean/palomar/CompatibleCuts/comparator.json) selects 15 statements and enables NanoDa.
- [formalization.yaml](lean/palomar/CompatibleCuts/formalization.yaml) records sources, the statement map, external boundaries and the uncompiled status.
- [Audit.lean](lean/scripts/Audit.lean) requests an axiom audit of every target after compilation.

The package is prepared for local validation and subsequent submission. No validation service acceptance is asserted.

## Limits and next questions

The compatibility question is answered by the reduction. The optimal approximation ratio on arbitrary compatible input and the distinct restriction of **all** triplets from a fully resolved tree remain outside this result. The constructed inputs are generally sparse compatible subsets. Every fixed `q` has hardness on sufficiently large source graphs; the exact formula above explicitly requires `q−1≤n` when `q≥3`.

The sources were checked on 29 November 2026. The source article still states the compatibility question as open; the search found no later resolution. That does not replace specialist novelty review.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI Codex developed the reduction, manuscript, Lean draft and independent checks; a separate parent agent reviewed the work. Apache-2.0, as in the repository [LICENSE](../LICENSE).
