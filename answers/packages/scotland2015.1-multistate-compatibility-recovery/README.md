# Recovering multistate compatible characters

An observed state-pair graph and a degree threshold recover a planted jointly compatible family of unordered multistate characters and its unknown size. The result assumes two signal columns with each state occurring at least a specified number of times. Uniform noise columns need only be pairwise independent. The paper gives a finite failure bound and proves that the recovered family is the unique largest compatible family on the success event.

For six taxa the paper also gives an exact expected parsimony score difference between two tree shapes under uniform noise. The general comparison with maximum parsimony for growing taxon counts remains open.

## Recover the signal columns

Input JSON contains one array per character column. Save the following as input.json.

    {"states": 3, "columns": [[0,0,1,1,2,2], [0,0,1,1,2,2]]}

    python3 src/recover.py input.json --output result.json

The output gives the chosen column indices, degrees and a certificate for uniqueness of the largest sparse-pair clique. Exact recovery of the planted compatible family follows from the model assumptions on the separation event.

## Manuscript and Lean

[Manuscript](docs/paper.pdf) · [LaTeX source](docs/paper.tex)

Lean, NanoDa and verified Con-Ron accepted the 16 original targets. They cover finite support counts, the incidence-graph edge bound, the exact degree rule and its finite failure probability. The tree-convexity characterization used to interpret the graph model is from the cited literature. The six-taxon parsimony calculation is in the manuscript.

    cd lean
    lake build

[Results](lean/MultistateRecovery/Targets.lean) · [Palomar metadata](lean/palomar/MultistateRecovery/formalization.yaml) · [Standalone archive](submission.zip)

The-Anh Vu-Le directed the work. OpenAI ChatGPT contributed the arguments, implementation, manuscript and formalization. [Apache-2.0](LICENSE)
