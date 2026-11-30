# Sparse exact evaluation of QS-Net septet weights

Question [`qs-net.1`](https://doi.org/10.3389/fgene.2019.00607) asks for faster computation of QS-Net's expensive `3|4` split weights.

This draft supplies an exact sparse replacement for the dense `35*C(n,7)` septet table. Given a dictionary containing only nonzero sextet weights on `s` six-taxon supports, it takes **O(n+s+s(n−6)) expected dictionary/arithmetic operations** and **O(n+s) working storage**, excluding streamed output. It outputs every positive septet once, with absent records exactly zero. Balanced dictionaries give a deterministic logarithmic factor. With `m` raw records including zeros/duplicates, the bound is O(n+m+s(n−6)). The supplied alignment initializer is outside this stage's bound.

A constant positive input makes all `35*C(n,7)` outputs positive, so this does not assert a sub-septic dense bound or improve the full QS-Net pipeline's stated complexity.

## A precise source correction

For the alignment `AAA, AAA, AAA, GCC, CGC, CCG, CCC`, all sextets on the first six taxa vanish, while the published formula gives `123|4567` weight **1/6**. More generally, when only the four sextets incident to one triple are nonzero with weights `q₀,…,q₃`, the septet weight is half the sum of the two smallest entries.

This refutes the paper's zero-sextet extension rationale and literal six-taxon initialization. **The released implementation initializes all seven-taxon splits and does not make that initialization error.** This package does not claim a reproduced failure of the released full program.

## Files and reproduction

- [Manuscript source](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Exact streaming implementation](code/sparse_septets.py).
- [Independent checks](checks/verify.py) and [recorded results](checks/results.json).
- [Literal DNA witness](checks/dna_counterexample.json).
- [Lean definitions](lean/SparseSeptet/Defs.lean) and [proof drafts](lean/SparseSeptet/Main.lean).
- Palomar Challenge/Solution, metadata and Comparator configuration are under `lean/palomar/SparseSeptet/`.

```sh
python3 checks/verify.py
python3 code/sparse_septets.py checks/dna_counterexample.json
```

The CLI also accepts JSON with `taxa` and a `sextets` list of `{left, right, weight}` records. It emits newline-delimited JSON for positive weights. Rational inputs remain exact. Core `sparse_septets` yields twice the unnormalized weights; the CLI divides by 2, or by `2L` for an alignment of length `L`.

The check suite replays 144 label orders directly, compares 6,300 local evaluations, checks 256 star-family instances and 1,575 dense outputs, and verifies support ownership. It also matches the 72 distinct formula coefficient rows to the released `MinSeptet.cpp`. To repeat that source extraction, supply the original file:

```sh
python3 checks/verify.py --original-minseptet /path/to/MinSeptet.cpp
```

The audited source is commit `d121ba9cea8105caed4bd0836ec23f8347935646`; its SHA-256 and the coefficient digest appear in `checks/results.json`.

## Formal and research status

**Partial answer to the catalogue question; reviewed, uncompiled Lean drafts.** Main proofs contain no admissions or custom axioms. The paper gives a result-to-Lean table. Canonical ownership, actual one-taxon support generation, exact visit counts, finite evaluation bounds, the full local formula and DNA site counts are represented explicitly.

The formal cost model counts visits and probes. Standard dictionary/space accounting connects this model to the implementation; the Python interpreter is not formalized. Lean elaboration, kernel verification, Comparator, NanoDa and Palomar acceptance are not claimed. Intentional Challenge holes are distinct from the supplied proof library and Solution.

Existing QS-Net equations and dense implementation are credited to Tan et al. A targeted prior-PR/literature audit found no earlier `qs-net.1` attempt; historical priority remains subject to expert review. The complete larger-split phase and integration into the original C++ program remain open here.

## Complete submission bundle

- [submission.zip](submission.zip): manuscript, proof drafts, pinned project, checks, and Palomar inputs.
- [manifest.json](manifest.json) and [submission.sha256](submission.sha256): source-file and archive checksums.
- Run `python checks/static_review.py` for the independent package consistency checks and `python checks/package.py` to regenerate the archive.

The archive is prepared for submission; no external submission or kernel verification is claimed.
