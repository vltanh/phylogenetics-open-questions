# The greatest four-point completion of a weighted 2-tree

**Claimed for leclerc1995.3.** Leclerc asked in 1995 whether his minimum-spanning-tree fit optimizes an objective and shares theoretical properties with single linkage. For every basis his procedure can select, the fit simultaneously maximizes every pair distance among all four-point tables preserving the basis weights. Consequently it is the unique maximizer of any positively weighted sum of pair distances. This also holds for every weighted 2-tree with arbitrary real edge weights.

[Draft paper](docs/paper.pdf) · [LaTeX source](docs/paper.tex) · [Standalone theorem statements](lean/palomar/TwoTree/Challenge.lean) · [Lean proofs](lean/TwoTree/Main.lean)

## What the theorem lets you decide

For any additional table of lower bounds, a compatible completion exists exactly when the computed fit clears every bound. For a complete observed table, if a largest absolute error occurs at an underestimated entry, that entry certifies optimal uniform error among completions of the measured basis.

The single-linkage comparison has a sharp limitation. On the path metric capped at two, the consecutive unit edges form the unique MST. The fit on its measured basis sends the endpoint distance from two to the full path length. The overshoot is exactly the number of labels minus three, for every size at least three.

## Prior work and scope

The catalogue locates the question in Section 7, pp. 233–234, of [Leclerc (1995)](https://doi.org/10.1007/BF03040856). We checked the MST basis against its author's subsequent treatment. Leclerc and Makarenkov give the four-point convention, the triangle recurrence, the MST-derived 2-tree, its fitting map and its characterization by well-formed triples. Guénoche, Leclerc and Makarenkov study when the triangle completion is the only possible extension. Chepoi and Fichet derive subdominant fits under a fixed-basepoint constraint. [Leclerc and Makarenkov (1998), Proposition 2.3 and Sections 3, 4.1, 4.2.2, 5](https://www.labunix.uqam.ca/~makarenkov_v/makarenv/2-trees.pdf) · [Guénoche, Leclerc and Makarenkov (2004), Section 4.2](https://www.labunix.uqam.ca/~makarenkov_v/makarenv/Article_DM2G.pdf) · [Chepoi and Fichet (2000)](https://doi.org/10.1006/jmps.1999.1270)

A November 30, 2026 search of the catalogue, draft index, public PR history, and literature on partial metric extension, maximal completions, subdominants and triangle fitting found these antecedents. We did not find the entrywise-greatest theorem over the full 2-tree fibre or the capped-path overshoot family stated there. Earlier repository drafts for leclerc1995.4 and leclerc1995.5 address MST structure and least-squares fitting with fixed MST edges. This proof treats the entire selected 2-tree as measured. The 1995 journal full text was unavailable in this search. The original author's 1998 coauthored description supplies the exact recurrence and basis used here.

## Verification

The Lean project pins Lean and Mathlib at v4.37.0-rc1. Its public statements use the same signed four-point convention and ordered 2-tree construction as the paper. Theorem 1 proves feasibility and extremality. The Challenge also compares the ordinary-distance recurrence, the optimizer and feasibility consequences, the uniform-error certificate, and the capped-path family including its edge-cost certificate. The graph realization of four-point functions and the historical definition of the MST basis are cited results.

From this directory run

```sh
(cd docs && latexmk -pdf paper.tex)
python3 checks/verify.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/TwoTree/comparator.json
```

The pinned build passed, and the audit checked 197 declarations against the three standard Lean axioms. Comparator accepted all eleven Challenge statements in the Lean and NanoDa kernels. Palomar’s metadata loader and local Lean-source checks passed.

The exhaustive check tests all 2,078 five-label four-point tables with off-diagonal entries in {-1, 0, 1}, over fifteen labelled 2-tree insertion schemes. It verifies 31,170 comparisons, including 17,205 with a strict inequality, and tests path overshoots through 64 labels.

For Palomar select the project path `drafts/leclerc1995.3-greatest-completion/lean`, the comparator configuration `palomar/TwoTree/comparator.json` and the metadata `palomar/TwoTree/formalization.yaml`. [Registry metadata](lean/palomar/TwoTree/formalization.yaml) · [Credits](docs/CREDITS.md) · [Apache-2.0 license](lean/LICENSE)
