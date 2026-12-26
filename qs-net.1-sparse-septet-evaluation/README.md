# Sparse QS-Net septet evaluation and certificates for positive full splits

Question [`qs-net.1`](https://doi.org/10.3389/fgene.2019.00607) asks for faster computation of QS-Net's expensive `3|4` split weights.

**Question status: Partial. Mathematical results: Claimed. Formal status: source-reviewed, uncompiled Lean drafts.** See [STATUS.md](STATUS.md) for the claim/checkpoint boundary.

This draft supplies an exact sparse replacement for the dense `35*C(n,7)` septet table. Given a dictionary containing only nonzero sextet weights on `s` six-taxon supports, it takes **O(n+s+s(n−6)) expected dictionary/arithmetic operations** and **O(n+s) working storage**, excluding streamed output. It outputs every positive septet once, with absent records exactly zero. Balanced dictionaries give a deterministic logarithmic factor. With `m` raw records including zeros/duplicates, the bound is O(n+m+s(n−6)). The supplied alignment initializer is outside this stage's bound.

A constant positive input makes all `35*C(n,7)` outputs positive, so this does not assert a sub-septic dense bound or improve the full QS-Net pipeline's stated complexity.

## Complete certificates for the full-split stage

The package also characterizes every positive full split with at least four taxa on each side. Write `F(T,D)` for the septet table and `H(T,E)` for the minimum over four-subsets of `E`. For a positive split `A|B`, choose any triple `T⊆A` and a minimizing quadruple `D⊆B`. Then

`A = T ∪ {x outside T∪D : H(T,D∪{x}) < F(T,D)}`.

Fixing an anchor in `T` gives at most **C(n−1,2)C(n−3,4)** certificates and hence that many positive balanced full splits. The sharper bound is the number `P` of positive anchored septets. This applies to every nonnegative rational septet table, without a phylogenetic compatibility assumption.

The supplied reconstruction executable decodes these certificates, deduplicates candidates, and evaluates the actual full weight before accepting them. It separately enumerates all three-sided full splits, so it returns all positive full splits with at least three taxa per side for `n≥7`. The separate quartet-based 1-sided/2-sided outputs are outside this executable. Decoding and verification use at most `5nP` and `48*C(n,4)^2*P` septet probes. Its dense **O(n^14)** bound is a completeness guarantee, not a dense speedup. Working storage is O(n+m₇+nC), where `m₇` is the stored septet count and `C≤P` the number of distinct decoded candidates.

## A precise source correction

For the alignment `AAA, AAA, AAA, GCC, CGC, CCG, CCC`, all sextets on the first six taxa vanish, while the published formula gives `123|4567` weight **1/6**. More generally, when only the four sextets incident to one triple are nonzero with weights `q₀,…,q₃`, the septet weight is half the sum of the two smallest entries.

This refutes the paper's zero-sextet extension rationale and literal six-taxon initialization. **The released implementation initializes all seven-taxon splits and does not make that initialization error.** This package does not claim a reproduced failure of the released full program.

## Files and reproduction

- [Manuscript source](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Exact streaming implementation](code/sparse_septets.py).
- [Exact full reconstruction from certificates](code/reconstruct_full.py).
- [Independent checks](checks/verify.py) and [recorded results](checks/results.json).
- [Full-stage checks](checks/verify_full.py) and [recorded results](checks/full_results.json).
- [Literal DNA witness](checks/dna_counterexample.json).
- [Local definitions](lean/SparseSeptet/Defs.lean) and [proof drafts](lean/SparseSeptet/Main.lean).
- [Full-stage definitions](lean/SparseSeptet/FullDefs.lean) and [proof drafts](lean/SparseSeptet/Full.lean).
- Palomar Challenge/Solution, metadata and Comparator configuration are under `lean/palomar/SparseSeptet/`.

```sh
python3 checks/verify.py
python3 code/sparse_septets.py checks/dna_counterexample.json
python3 checks/verify_full.py
python3 code/reconstruct_full.py checks/dna_counterexample.json
```

The CLI also accepts JSON with `taxa` and a `sextets` list of `{left, right, weight}` records. It emits newline-delimited JSON for positive weights. Rational inputs remain exact. Core `sparse_septets` yields twice the unnormalized weights; the CLI divides by 2, or by `2L` for an alignment of length `L`.

The reconstruction CLI accepts the same inputs, or a `septets` list whose left/right records have three/four taxa. With explicit septets, the listed rational weights are used directly. Its output has the same newline-delimited JSON format. On the DNA witness it returns `123|4567` with weight `1/6`.

The check suite replays 144 label orders directly, compares 6,300 local evaluations, checks 256 star-family instances and 1,575 dense outputs, and verifies support ownership. It also matches the 72 distinct formula coefficient rows to the released `MinSeptet.cpp`. To repeat that source extraction, supply the original file:

```sh
python3 checks/verify.py --original-minseptet /path/to/MinSeptet.cpp
```

The audited source is commit `d121ba9cea8105caed4bd0836ec23f8347935646`; its SHA-256 and the coefficient digest appear in `checks/results.json`.

The full-stage suite independently evaluates the original eight differences. It checks a planted balanced split with rational perturbations, a constant table, a zero table, and invariance under reversing the anchor/input order.

## Formal and research status

The **45 Palomar targets** cover all 26 public theorems in `Main.lean` and 19 in `Full.lean`. Proofs contain no admissions or custom axioms. The paper gives a result-to-Lean table. Canonical ownership, actual one-taxon support generation, exact visit counts, finite evaluation bounds, the full local formula, DNA site counts, full-split decoder and certificate cardinalities are represented explicitly.

The formal cost model counts visits and probes. Standard dictionary/space accounting connects this model to the implementation; the Python interpreter is not formalized. Lean elaboration, kernel verification, Comparator, NanoDa and Palomar acceptance are not claimed. Intentional Challenge holes are distinct from the supplied proof library and Solution.

Existing QS-Net equations and dense implementation are credited to Tan et al. A targeted prior-PR/literature audit found no earlier `qs-net.1` attempt; historical priority remains subject to expert review. Improving dense full reconstruction and integration into the original C++ program remain open here.

The possible circular-input Θ(n^11) runtime obstruction is **checkpoint only**, not a manuscript theorem or Palomar target. [RESEARCH.md](RESEARCH.md) records its exact finite evidence and missing bridges. The [checkpoint script](checks/circular_checkpoint.py) and [results](checks/circular_checkpoint_results.json) preserve that work without upgrading it to a claimed global result.

## Complete submission bundle

- [submission.zip](submission.zip): manuscript, proof drafts, pinned project, checks, and Palomar inputs.
- [manifest.json](manifest.json) and [submission.sha256](submission.sha256): source-file and archive checksums.
- Run `python checks/static_review.py` for the independent package consistency checks and `python checks/package.py` to regenerate the archive.

The archive is prepared for submission; no external submission or kernel verification is claimed.
