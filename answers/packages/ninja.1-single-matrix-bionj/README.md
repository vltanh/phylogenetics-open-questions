# One-matrix BioNJ in the external-memory NINJA search

For distinct active clusters, the BioNJ variance equals the stored distance plus one offset for each cluster. The ordinary distance row sums and the two offsets give the reduction coefficient. The external-memory integration stores one distance matrix and a scalar per active row.

Wheeler's frozen-score identity requires a lower bound on the sum of two corrections. The pinned Rust source uses the two smallest corrections. The manuscript gives a metric and a frozen-heap state in which the maximum printed in the original paper gives a false stop. The exact theorem concerns all-pairs BioNJ choices with a fixed tie order. [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Wheeler](https://wheelerlab.org/files/NINJA2009.pdf) · [Gascuel](https://doi.org/10.1093/oxfordjournals.molbev.a025808)

## Reference and native checks

Run `python -B checks/check.py` for exact rational traces, the filter counterexample, and the additive workload example. Run `python -B checks/verify_independent.py` for a separate covariance recurrence and weighted-tree comparison.

The patch targets Rust NINJA revision `96240cfa04f10b6bffcd09461307e0a57a4b9745`. Its [source archive](https://codeload.github.com/TravisWheelerLab/NINJA/tar.gz/96240cfa04f10b6bffcd09461307e0a57a4b9745) has SHA-256 `5f5c962156a1caa32c0681ea02d8ae4fdc132aeb33d8fbd1623b5addf423fbe5`. In the extracted source, run `git apply --unidiff-zero /path/to/native/ninja-bionj.patch` and build with `cargo build --locked --release`. The Rust compiler for this replay is 1.85.1. [Patch](native/ninja-bionj.patch) · [Upstream license](native/UPSTREAM-LICENSE)

Pass `--bionj` to select the external-memory engine. Use `--in_type d` for a PHYLIP distance matrix and `--tmp_dir` for scratch data. The native program retains upstream floating-point storage. It rereads represented distances for frozen candidate evaluation and keeps the raw BioNJ limbs. Near ties can depend on rounding.

Run `python -B checks/check.py /path/to/patched/ninja /path/to/scratch --large` for small native comparisons and fixtures that exercise frozen heaps and on-disk window flushes. With both binaries built, `python -B checks/verify_independent.py /path/to/patched/ninja /path/to/upstream/ninja /path/to/scratch` checks native patristic distances and ordinary NJ output on the counterexample fixture.

## Lean scope

Lean proves the variance offset and row-sum identities, the clipped coefficient, the pairwise filter inequalities, the lower bound using two distinct minimum corrections, and the arithmetic of the frozen-filter witness. The manuscript gives the exact merge induction. The native execution checks cover the floating-point implementation. [Lean proof](lean/NinjaBioNJ/Main.lean) · [Archive](submission/palomar-submission.tar.gz) · [Checksum](submission/SHA256SUMS)

Travis J. Wheeler developed NINJA and posed the question. Olivier Gascuel developed BioNJ. The-Anh Vu-Le directed the research.
