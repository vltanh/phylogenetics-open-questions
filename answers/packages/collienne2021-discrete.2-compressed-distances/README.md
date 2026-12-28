# Exact discrete coalescent distances without iterating over time

**Result status: Claimed.** The general distance-computation question is answered by removing the linear dependence on the height bound. All 111 original targets are checked by both Lean and NanoDa. The result is unpublished and remains Claimed. See [STATUS.md](STATUS.md).

Question **`collienne2021-discrete.2`**, from Collienne et al. (2021), asks whether
`DCT_m` distances can be computed faster than the `O(m n)` FindPath+ algorithm.

This draft gives an exact **`O(n²)` word-operation algorithm** for arbitrary raw
binary trees, using **`O(n)` working words**, with word size
`O(log(m+1) + log(n+1))`. The height bound is binary encoded. An optional shortest
path certificate contains at most **`2(n−1)²` blocks**. Expanded paths can still
have order `m n` unit moves.

The algorithm first moves a whole unoccupied target-time interval in one stable
push. For remaining current times `u_j` and next target time `r`, the new times
are `max(u_j, r+j)`, with exact cost the sum of their increments. It then pulls the
target cluster through occupied ranks, jumping empty intervals. Two target-child
representatives and a linear color pass give constant-time NNI choices. The
published FindPath+ shortestness theorem is explicitly credited.

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Raw-tree implementation](checks/dct_distance.py).
- [Independent checks](checks/verify.py) and [recorded results](checks/verification.json).
- [Lean definitions and proofs](lean/CompressedDCT/).
- [Palomar Challenge, Solution, comparator and metadata](lean/palomar/CompressedDCT/).
- [Source and novelty audit](SOURCE_AUDIT.md), [verification scope](VERIFICATION.md),
  and [statement correspondence](THEOREM_MAP.md).

## Status

The mathematical proof answers the general distance-computation question in the
height parameter. It does not give a subquadratic algorithm when `m=n−1`, solve
real-valued t-space geodesics, or improve explicit full-path output below its
output size.

**The pinned Lean project builds and all 111 original targets pass both kernels.**
The complete library and standalone replay pass enforcing axiom audits, covering
589 and 583 declarations respectively. Only standard axioms occur. No Palomar
submission or human endorsement is claimed. The mathematical state,
legality, MRCA, and counting lemmas are verified Lean proofs; the published
FindPath+ optimality and its prefix invariant are cited background. The Python
program is independently tested, not extracted from Lean.

## Use

Input leaves are `0,...,n−1`; a branch is `(positive_integer_time, left, right)`.
Every internal time must be distinct and exceed its children's times.

```python
from checks.dct_distance import distance, replay

T = (10**100, (1, 0, 1), 2)
R = (10**100 + 7, 0, (10**99, 1, 2))
d, blocks = distance(T, R, witness=True)
assert replay(T, blocks)[0] == d
```

The default `check=False` mode has the stated operation count. Diagnostic
`check=True` repeatedly computes clade sets and has extra work; it is used by the
checker. Parsing uses explicit stacks, so long caterpillars do not require
increasing Python's recursion limit.

## Reproduce

```sh
python checks/verify.py
python lean/scripts/sync_submission.py --check
python checks/verify_metadata.py
python checks/build_submission.py --check
```

Rebuild the paper with two runs of `pdflatex -output-directory docs docs/paper.tex`.
The metadata check requires PyYAML and jsonschema. Its official v0.4 schema is
bundled for reproducibility. The Lean project pins Mathlib and Lean at
`v4.37.0-rc1`. The following are the
formal verification commands, executed during integration:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lean scripts/FullAudit.lean
lake env lean scripts/FullSolutionAudit.lean
lake env lake comparator --config=palomar/CompressedDCT/comparator.json
```

Collienne’s [2021 thesis](https://hdl.handle.net/10523/12606), Section 4.2.2, p. 78, already proposes combining consecutive length moves when computing a scalar distance. The contribution here is the stable whole-gap formula, complete event schedule and uniform quadratic operation bound. The inspected thesis retains the time scan and gives no such bound. See [SOURCE_AUDIT.md](SOURCE_AUDIT.md).

The standalone submission archive includes the paper and complete project.
Its project path is `collienne2021-discrete.2-compressed-distances/lean`.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI ChatGPT developed the acceleration,
implementation, manuscript, and Lean proof draft; a separate agent reviewed the
mathematical and formal arguments. Collienne and coauthors proved the original
shortest-path theorem and devised the target-cluster fixing strategy.
Apache-2.0, as in the repository's [LICENSE](LICENSE).
