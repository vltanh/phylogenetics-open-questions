# Reticulated-cherry attachment and bounded triple reconstruction with near-stacks

This draft advances `francis2026.1`. If a genuine oriented reticulated cherry is known, two of the source's rooted-triple conditions recover its other-parent visibility set. Reattachment is then unique in the class without near-sibling reticulations. A smallest collision between different networks would have no ordinary cherry and no common oriented reticulated cherry. [Paper PDF](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Source audit](SOURCE_AUDIT.md)

Two witnesses show why recognizing a shared cherry remains a separate step. The source test accepts a false pair on five leaves and misses both genuine reticulated cherries in a seven-leaf network with no ordinary cherry. Exact enumeration finds no collision in the conjectured class through ten leaves, over all labellings.

## Executable verification

```sh
python checks/verify.py
python checks/verify.py --through 10
```

The first command checks both witnesses and the complete network census through eight leaves. The second extends the census to ten leaves. It checks 247,235 unlabelled shapes at that final size, including 181,025 with near-stacks, using exact triple signatures with every minimizing relabelling and an injective network code. The ten-leaf run is memory intensive. The manuscript proves completeness of the generator and explains the labelled comparison. Python 3.10 or later is sufficient.

## Lean and Palomar

Six statements with unfinished proofs cover visibility-set uniqueness, eligible attachment-head uniqueness, the minimal-collision restriction, the two recognition witnesses, and the finite leaf bound. Lean elaboration, compilation and the Comparator are deferred. The all-size conjecture remains open.

[Standalone source archive](submission/palomar-submission.tar.gz) · [SHA-256](submission/SHA256SUMS) · [Pinned toolchain](lean/lean-toolchain) · [Dependency manifest](lean/lake-manifest.json) · [Palomar metadata](lean/palomar/NearStack/formalization.yaml)

Andrew Francis and Charles Semple posed the conjecture. The-Anh Vu-Le directed the research. OpenAI Codex (GPT-6.2) assisted with the proofs, source audit, witness verification, census and Lean drafting.
