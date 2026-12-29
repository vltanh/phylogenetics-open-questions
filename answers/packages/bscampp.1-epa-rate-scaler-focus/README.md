# A site-by-rate scaling error in EPA-ng fragment placement

This is a partial answer to `bscampp.1`. EPA-ng v0.3.8 advances the scaling counter by one cell per site during focused placement even when each site contains one counter per rate. Its default switches to per-rate counters above 2,000 tips. A stride-only correction recovers the singleton edge and score in a controlled batch example. The original benchmark's error attribution remains open. [Draft paper](docs/paper.pdf).

- [Research notes](RESEARCH.md) document source and experiment scope and give reproduction commands.
- [Saved observations](checks/observations.json) contain the compared scores and edges, the input pins and the build environment.
- Run `python3 checks/verify.py` for exact arithmetic checks and verification of the saved comparisons. Run `python3 checks/generate.py OUTDIR` to regenerate the input fixture.
- The [Lean project](lean/) pins Lean and Mathlib and contains six unfinished arithmetic proofs. The [standalone Palomar archive](submission.zip) includes the draft sources, manuscript and checks. Lean and Comparator compilation are deferred. File digests are in [MANIFEST.sha256](MANIFEST.sha256).

Eleanor Wedell, Chengze Shen and Tandy Warnow posed the question. The-Anh Vu-Le directed the work. OpenAI Codex wrote the mathematical analysis, manuscript, checks and Lean draft.
