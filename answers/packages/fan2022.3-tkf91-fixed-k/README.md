# Mutual contiguity of fixed-word count laws under TKF91

This draft extends the earlier mathematical answer to [fan2022.3](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions/fan2022.3.json). [PR #209](https://github.com/vltanh/phylogenetics-open-questions/pull/209) already proves the positive-overlap obstruction for a fixed word spectrum under TKF91. Here one-family replacements and a multinomial upper bound also give mutual contiguity. Every sequence of events with probabilities tending to zero under one tree has probabilities tending to zero under the other.

The two regimes use deterministic growing root length with matching root-to-tip times, and the long-sequence equilibrium experiment with common positive rates approaching the critical insertion-to-deletion ratio. The equilibrium conclusion allows different root-to-tip times. The statistics may include the root length and all leaf lengths. Every observed leaf has a positive pendant edge.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and scope audit](docs/SOURCES.md)
- [Exact finite checks](checks/verify.py)
- [Lean definitions](lean/TkfWordOverlap/Core.lean), [theorem targets](lean/palomar/TkfWordOverlap/Challenge.lean) and [formal scope](LEAN.md)
- [Standalone Palomar source](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

Run the finite checks with Python. They cover 99,549 anchored replacements, 11,876 coordinate reconstructions, and 36 exact birth–death mean and geometric-range cases. A separate Codex agent reviewed both the overlap proof and the new rare-event transfer, and independently tested replacement and geometric examples.

Fan, Legried and Roch posed the problem. The-Anh Vu-Le directed the work. OpenAI Codex developed this extension and prepared the paper, checks and Lean draft.

The continuation computes the limiting total variation in the fixed-rate experiment. The limit compares the finite per-row endpoint divergence and a Gaussian of the remaining count fluctuations. It also applies to the joint equilibrium observation along rates converging to a common positive value. Run `python -B checks/verify_limit.py` for additional exact divergence, regeneration, translation and birth–death variance checks.

Rebuild the archive with `python -B checks/build_archive.py`.
