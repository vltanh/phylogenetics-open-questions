# Which maps are pair-HMM inference functions?

In the free-parameter pair HMM of Pachter and Sturmfels, one scoring vector must explain every entry of a proposed alignment map. The draft characterizes exactly when this is possible using balanced collections of local path replacements. It gives certificates of impossibility using at most `ℓ² + 9` detours. It also gives efficient checks without enumerating alignments and a separate treatment of lexicographic ties on parameter boundaries.

- [Manuscript (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source, prior work, exact model and scope](RESEARCH.md)
- [Executable finite checks](checks/verify.py)
- [Lean statements](lean/AlignmentDetours/) and [standalone Palomar source](submission/README.md)

Run `python3 checks/verify.py` to replay the integer checks. It compares the proposed algorithms against direct path enumeration and independently checks the classification of one-letter alignment maps.

Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned. The six Lean proofs are unfinished. Compilation and Comparator execution are deferred.

Lior Pachter and Bernd Sturmfels posed the question. The-Anh Vu-Le directed the work. OpenAI Codex drafted the arguments, checks and Lean statements.
