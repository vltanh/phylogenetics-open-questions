# Palomar source package for ranwez2002.1

The archive is a standalone Lean project. It contains the toolchain and the pinned Mathlib lockfile. Its Challenge and Solution modules are under `palomar/TripleCov/`.

Seven library bodies in `TripleCov/Core.lean` use `sorry`. The Solution delegates to them and Challenge has the corresponding placeholders. Lean, Comparator and NanoDa were deferred. The TeX and PDF are in `docs`, with a statement map and source audit. The reference check uses the pinned Python dependencies and can be run from the archive root with `OPENBLAS_NUM_THREADS=1 python checks/verify.py`.

The-Anh Vu-Le directed the work. OpenAI Codex drafted the research and artifacts.
