# Dominating representatives for dense rooted triplets

**Partial for `bordewich2020.5` and `steel2007-challenges.1`.** A data-dependent decomposition reduces minimum-level reconstruction to induced triplet tables. Its width is the largest number of representatives at an internal node. The algorithm is fixed-parameter tractable in this width, which can be arbitrarily large on a level-one input. Whether the problem is fixed-parameter tractable in the level alone remains open.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Sources and earlier attempts](docs/sources.md) · [Lean definitions](lean/DominantTaxa/Defs.lean) · [Lean statements](lean/DominantTaxa/Results.lean) · [Palomar source directory](lean/palomar/DominantTaxa)

## Run the decomposition

Supply a JSON object with integer taxa and one or more triplets for each set of three taxa. A triplet `[a,b,c]` denotes `ab|c`. The output lists each block, its children, its representatives and their induced observations. At width at most three it also contains an explicit optimal network as a root, arcs and a map from leaf vertices to taxon labels. At larger width the local tables can be passed to a separate dense-triplet reconstruction algorithm.

```sh
python3 decompose.py <<'JSON'
{"taxa":[0,1,2,3],"triplets":[[0,1,2],[0,1,3],[0,2,3],[1,2,3],[1,3,2]]}
JSON
python3 checks/verify.py
```

## Verification and attribution

The checks ran on all 2,401 dense four-label inputs at caps zero and one. The independent root-fork and root-gall oracle found 15 and 549 feasible instances. All 199 networks emitted on these inputs were checked by decoding their switchings. Twelve further examples test the unbounded-width construction, and five nested examples exercise recursive grafting. Two pdfLaTeX passes produced the four-page PDF. Static registry metadata, source policy and agreement of the four target signatures were checked.

The Lean draft uses finite acyclic digraphs, one-parent switchings and biconnected vertex sets. It expresses the factor theorem at every level cap, the bounded-order obstruction, the level-one width barrier and the exact three-taxon optimum. `factor_iff`, `small_obstruction`, `unbounded_at_one` and `three_taxa` have unfinished proofs. The Challenge repeats the targets with intentional placeholders. The running time bound, Python implementation and explicit grafting procedure are justified in the manuscript. Lean compilation, axiom audit, Comparator and registry preflight were deferred.

The Formal Phylogenetics project supplied the catalogue and research direction. OpenAI Codex derived the representative criterion, wrote the manuscript and implementation, prepared the Lean draft and ran the listed checks. Published results and their authors are credited in the manuscript. The mathematical argument and source correspondence await independent review.
