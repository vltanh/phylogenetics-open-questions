# Certifying divide-and-conquer cuts for incremental quasi-affine multiple alignment

Konagurthu and Stuckey ask whether their incremental Carrillo–Lipman method can be combined with divide-and-conquer and quasi-affine gap penalties for long inputs. This package certifies proposed all-row anchor columns. It cuts the input there, solves each resulting block with the exact incremental algorithm, and returns an unrestricted optimal alignment. Instances without a certified cut use the same exact incremental solver over the full input.

For each projected pair, the algorithm measures the loss of requiring and of avoiding the anchor match. It tests a cheap avoid-only minimum cut and, when needed, computes the stronger joint lower bound over nontrivial row partitions. Nonnegative gap openings justify dropping all-gap columns when computing pair lower bounds. The incremental block solver keeps the gap context required by the original objective.

- [Research draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and prior work audit](SOURCE_AUDIT.md)
- [Certified divide-and-conquer implementation](checks/anchor_cuts.py) and [synthetic examples](checks/synthetic.py)
- [Lean proofs](lean/AnchorCuts/Main.lean), [locked dependencies](lean/lake-manifest.json) and [Palomar metadata](lean/palomar/AnchorCuts/formalization.yaml)
- [Standalone source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

From this directory, run the Python 3 standard-library checks.

```sh
python checks/synthetic.py
python checks/verify.py
```

To call the wrapper from Python, import `Instance` and `solve` from `checks/anchor_cuts.py` with `checks` on the module path. Build an instance from row strings, directional gap-opening and extension matrices, and a substitution cost function of the two row indices and residues. The feasible incumbent is a sequence of nonzero bit masks, one per aligned column, with bit `i` set whenever row `i` emits a residue. The result includes optimum cost, emitted masks, certified cuts and residual block dimensions. Costs are minimized, openings must be nonnegative, and the same charges apply at sequence ends.

The four-row synthetic example has 65 residues per row. The certificate recognizes 61 cuts and returns exact cost 56. The sum of the four-dimensional block volumes is 686, compared with 18,974,736 coordinates for the unsplit lattice. These counts measure full-dimensional grid volume. End-to-end biological benchmarks and a uniform speed guarantee remain open.

The executable imports a byte-for-byte pinned copy of the exact incremental solver in draft [PR #1492](https://github.com/vltanh/phylogenetics-open-questions/pull/1492). The lower-bound graph and two-label lookup for affine projected pairs are credited to [draft PR #947](https://github.com/vltanh/phylogenetics-open-questions/pull/947). The [source audit](SOURCE_AUDIT.md) identifies the immutable dependency and describes the scopes of the partition bound and the cited drafts. The-Anh Vu-Le directed this research.

The Lean proofs cover projected reset deletion, the conditioned sum and cut bounds, the partition recurrence, strict forcing, the two-label minimum, the strict witness, and the gap boundary and block minimum identities. The manuscript derives the full path tables, subset algorithm, complexity and solver integration.

From `lean/`, use `lake build` and `lake env lean scripts/Audit.lean`. The Comparator configuration is `palomar/AnchorCuts/comparator.json`.
