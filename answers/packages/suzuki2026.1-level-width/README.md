# Width-parameterized Level Minimization

Question `suzuki2026.1` asks about input treewidth and scanwidth for finding a minimum-level support network. The [manuscript](docs/paper.pdf) gives an exact XP algorithm, an FPT threshold algorithm with the threshold included in the parameter, and an FPT approximation scheme parameterized by input width and precision. A family of binary ladders shows that the optimum can be unbounded even when treewidth is two and scanwidth is at most five. [Source audit](docs/RESEARCH.md)

The dependency-free Python checks compare finite profile recurrences with direct enumeration and verify 20,572 support networks in the explicit ladder family. Run `python -B checks/verify.py`. The profile module consumes supplied finite transition tables. Compilation of the monadic second-order formula into a transition table is covered in the paper by the finite-state theorem. [Reference recurrences](src/level_profiles.py)

The archive includes TeX/PDF and a pinned standalone Lean project. Four Lean proofs remain unfinished. Lean, Comparator and NanoDa execution were deferred. [Standalone archive](SUBMISSION.md)
