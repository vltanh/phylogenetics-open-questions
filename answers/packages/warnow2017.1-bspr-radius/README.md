# Finite-taxon safety radii for balanced SPR

This partial answer to `warnow2017.1` gives an arbitrary-start balanced-SPR safety radius strictly above (1/3) for every fixed taxon count. A constructive proof bounds the gain of one move that joins true sibling clades. The margin for that designated move is sharp. Exact enumeration proves the sharp radius (1/2) through eight taxa. For the GreedyBME, NJ and BioNJ presets, the paper derives (1/2) for exact arithmetic from the published initializer guarantees and the global BME radius. See [the draft paper](docs/paper.pdf) and [research notes](RESEARCH.md).

Run the exhaustive verifier from this directory with `python3 checks/verify.py`. It uses standard-library integer and rational arithmetic. The manuscript gives the certificate and the enumeration argument.

The [Lean project](lean/) pins the toolchain and complete dependency manifest. Nine proof bodies remain unfinished. The common-cherry graph step, the exact enumeration and the external initializer theorems are handled in the manuscript and verifier. The [standalone Palomar archive](submission.zip) contains the pinned source tree, manuscript and exact verifier. Both Lean and Comparator compilation are deferred. Use `sha256sum -c MANIFEST.sha256` and `sha256sum -c submission.zip.sha256` to verify the packaged files.

Tandy Warnow posed the question. The draft credits the authors of the earlier results. The-Anh Vu-Le directed the work and OpenAI Codex wrote the draft, verifier and Lean sources.
