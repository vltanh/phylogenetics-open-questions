# Binary optimal parsimony refinement at degree four

This package proposes a complete hardness answer to **`dcm2.2` (Huson–Vawter–Warnow, 1999)** and its explicit degree-four restatement **`wu2008.2` (Wu–Moulton–Steel, 2009)**. The decision problem is NP-complete for fully observed, unweighted binary characters even when the input tree has maximum degree four and every unresolved vertex lies on a single path.

The [draft paper](docs/paper.pdf) and its [LaTeX source](docs/paper.tex) give the construction and proof. The [Lean sources](lean/DegreeFour/) are **logically reviewed drafts, not compiled or kernel-verified proofs**. This follows the requested draft-only workflow. The independent exact checks and package checks described below have run; Lean, Comparator, and NanoDa have not.

## Exact result

For any simple graph `G` with `n` vertices and `m` edges, the reduction constructs a degree-four input tree with **`4n + 2` taxa** and an alignment of **`n + m` binary sites**. The optimum refinement score is

`2n² + (2n − 2)m − α(G)`,

where `α(G)` is the maximum independent-set size. The graph can be arbitrary; the result is not limited to tested graph sizes or a fixed number of taxa.

Every candidate refinement yields an explicit independent set whose cardinality is at least the deficit of its score from the baseline `K = 2n² + (2n − 2)m`. Conversely an independent set `S` yields a refinement of score exactly `K − |S|`. These are constructive translations. Restricting the source to graphs of maximum degree three gives at most `5n/2` sites, hence hardness with a site count linear in the number of taxa. The source restriction is a cited classical complexity theorem.

Degree three is immediate because the input tree is already binary. Thus four is the first hard degree under the usual phylogenetic-tree conventions.

## Construction

The base tree is the path from endpoint `L` through `v₁,…,vₙ` to endpoint `R`. Each `vᵢ` additionally supports two fixed two-leaf cherries `aᵢ,bᵢ`. Resolving `vᵢ` gives three choices:

| Choice | Rooted subtree, viewing from `L` toward `R` |
|---|---|
| `C` | `((a,b),tail)` |
| `A` | `(a,(b,tail))` |
| `B` | `(b,(a,tail))` |

Every site fixes `L=0,R=1`. A neutral cherry has leaf states `(0,1)`; it is fully observed and incurs one Fitch step. A constant port has `(0,0)` or `(1,1)`. Two neutral ports preserve the tail's Fitch set and add two steps in every local resolution.

- The vertex site for `i` gives `aᵢ=(1,1), bᵢ=(0,0)` and makes all other ports neutral. Its score is `2n − 1[rᵢ=B]`.
- The edge site for `{i,j}` gives `aᵢ=aⱼ=(0,0), bᵢ=bⱼ=(1,1)` and makes all other ports neutral. Its score is `2n − 2 + 1[rᵢ≠A and rⱼ≠A]`.

Writing `S={i:rᵢ=B}` and `Q={i:rᵢ≠A}` gives the uniform identity `score = K − |S| + e(Q)`. Deleting from `S` the smaller endpoint of every edge induced by `S` produces an independent set with at least `|S|−e(S)` elements. Since `S⊆Q`, this proves the reduction for all three local choices without excluding any candidates.

## Paper-to-Lean correspondence

| Paper | Lean declarations | Scope |
|---|---|---|
| Lemma 2.1 | `labelled_alignment`, `refinement_enumeration`, `taxon_count` | Fixed global taxon identities, painting all columns on the same labelled candidate, local binary refinement enumeration, exact taxon count |
| Lemma 3.1 | `neutral_message`, `neutral_spine` | Neutral ports for every possible tail state |
| Lemma 3.2 | `active_spine`, `vertex_score` | Actual binary vertex-site trees, arbitrary spine length and position |
| Lemma 3.3 | `pair_spine`, `edge_score` | Actual binary edge-site trees, arbitrary intervening gaps |
| Theorem 4.1 | `total_score_identity` | Exact sum for every ordered simple-graph edge set and every refinement |
| Lemma 4.2 | `cleanup_independent`, `cleanup_budget`, `extract_certificate` | Explicit independent-set extraction and score deficit |
| Theorem 4.3 | `realize_certificate`, `budget_equivalence`, `exact_optimum` | Both reduction directions and exact optimum |

The formal score is the explicit Fitch recurrence, implemented on literal binary Boolean-leaf trees. Its standard equivalence to minimum-change parsimony is cited from [Fitch (1971)](https://doi.org/10.1093/sysbio/20.4.406), rather than assumed as a Lean axiom. Generic graph-theoretic refinement corresponds to the three local expansions by the representation argument in the paper. Polynomial encoding/runtime bounds, Independent Set NP-completeness, and the resulting complexity-class statement are paper-level arguments using cited background; the Lean development certifies the concrete score-budget reduction.

`LabelTree` and `Taxon` explicitly preserve endpoint and port labels across sites. Shared unlabelled shape alone would be insufficient: `labelled_alignment` proves the stronger exact painting identities.

## Verification performed

`checks/verify.py` independently implements ordinary Fitch evaluation and conditional-cost Sankoff dynamic programming on the **actual trees**. The completed run checked:

- 4,647 binary site trees using both algorithms;
- all 1,099 simple graphs through five graph vertices;
- all 254,253 graph/refinement pairs for those graphs, including every `C/A/B` assignment;
- the exact score identity, `C→A` dominance, optimum formula, and explicit independent-set extraction.

The static package audit confirms ten identical Challenge/Solution theorem statements, byte-identical copied definitions, and no admissions or problem-specific axioms in the proof source drafts or Solution. The metadata validates against the published `formalization.yaml` v0.4 schema. These checks do not substitute for Lean compilation.

## Reproduce

From this directory:

```sh
python3 checks/verify.py
python3 lean/scripts/check_package.py
```

The pinned Lake build and axiom audit passed for 614 declarations. Sandboxed Comparator accepted all ten targets with Lean and NanoDa. Run the verification with:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/DegreeFour/comparator.json
```

The project pins Lean/Mathlib to `v4.37.0-rc1` and includes the reference project's exact dependency revisions. The independent Challenge imports only Mathlib and carries deliberate theorem holes. The Solution imports the project and provides all ten proofs. `comparator.json` allows only the standard Lean axioms and requests NanoDa checking.

## Palomar package

Project path: `dcm2.2-binary-degree-four-refinement/lean`

- [Independent Challenge](lean/palomar/DegreeFour/Challenge.lean)
- [Matching Solution](lean/palomar/DegreeFour/Solution.lean)
- [Comparator configuration](lean/palomar/DegreeFour/comparator.json)
- [Version 0.4 metadata](lean/palomar/DegreeFour/formalization.yaml)
- [Submission instructions](lean/palomar/DegreeFour/SUBMISSION.md)

The package includes the checked Comparator configuration and submission coordinates.

## Prior work and novelty review

The question originates in [DCM2 (1999), p. 124](https://cdn.aaai.org/ISMB/1999/ISMB99-015.pdf), and [Wu–Moulton–Steel (2009), Discussion](https://doi.org/10.1109/TCBB.2008.102) asks specifically about degree four. [Bonet et al. (1998)](https://doi.org/10.1089/cmb.1998.5.391) already establish binary parsimony hardness with unrestricted degree and bounded-degree hardness for a different objective, compatibility. Those published results are credited. Their algorithms parameterized by character count do not cover this construction, whose number of binary sites varies with the source graph.

This package claims the degree-four binary reduction as a new research draft, subject to human review and further novelty checking. It does not claim that a theorem becomes established literature merely because it has been added to the catalogue.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex agents found the construction, wrote the proof drafts and manuscript, and independently checked the mathematics and exact computations. No human line-by-line review or original-author endorsement is claimed.

Apache-2.0; see the repository [LICENSE](../../../../docs/LICENSE).
