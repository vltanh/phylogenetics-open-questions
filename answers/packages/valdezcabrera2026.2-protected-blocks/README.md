# Independent pruning schedules across protected splits in Towering space

Draft answer to `valdezcabrera2026.2`, the edge classification and schedule question in [Valdez-Cabrera and Willis, §5](https://doi.org/10.1016/j.aam.2026.103091).

For the protected anchor-core template, the global Towering distance is the square root of the sum of the cheaper squared costs in each module. Keeping a moving leaf uses an Owen–Provan support pair and its compatible coordinates. Pruning it uses its pendant coordinate and the two retained carrier lengths. The separator certificate covers competing paths through other leaf sets. It yields a shortest path with one event per module, sorted by its own crossing time. This gives an exact solution on the template with a supplied module partition.

The two-module example has squared distance 32, whereas a path that omits both moving leaves at once costs at least $\sqrt{40}$. The optimal schedule uses prune times $1/4$ and $3/4$. For general inputs, the best partition can depend on separators that vanish and on jointly moving edges.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex).
- [Source audit](SOURCE_AUDIT.md).
- [Exact solver](checks/solve.py), [two-module example](checks/example.json), and [executable checks](checks/verify.py).
- [Lean definitions](lean/ProtectedBlocks/Defs.lean), [theorem targets](lean/ProtectedBlocks/Main.lean), and [standalone Palomar source](submission/palomar-submission.tar.gz) with [SHA-256](submission/SHA256SUMS).

```sh
python3 checks/verify.py
python3 checks/solve.py checks/example.json
```

The solver uses the Python standard library and rational arithmetic. It receives the protected pendant length and the ordered module list. Each module has two positive carrier lengths, its mobile pendant lengths at the two endpoints, and its separator length. Optional `end_left_edge` and `end_right_edge` fields specify different carrier lengths at the second endpoint. The output contains the exact squared distance and the event schedule when the separator certificate holds. The tests check compatible orthants, constant speeds and legal jumps.

Lean 4 is pinned to `v4.37.0-rc1` and mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. All four theorem targets have unfinished proofs. Lean and Comparator checks are deferred. The draft represents the Towering metric by finite compatible orthant segments and legal zero-cost jumps, as used in the manuscript.

María A. Valdez-Cabrera and Amy D. Willis posed the question. The-Anh Vu-Le directed the research. OpenAI Codex (GPT-6.2) assisted with the source audit, proofs, solver, checks and Lean drafting. The package is licensed under Apache-2.0.
