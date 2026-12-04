# One-matrix BioNJ in the external-memory NINJA search

This draft addresses [ninja.1](../../../questions/ninja.1.json).
For distinct active clusters, the BioNJ variance is the stored distance
plus one offset for each cluster. The coefficient can therefore be
computed from ordinary distance row sums and two offsets. The external
search keeps one distance matrix and one additional scalar per row.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact reference](checks/ninja_bionj.py) and [checks](checks/check.py)
- [Patch for upstream Rust NINJA](native/ninja-bionj.patch) and [upstream license](native/UPSTREAM-LICENSE)
- [Draft Lean statements](lean/NinjaBioNJ/Main.lean)
- [Standalone Palomar package](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

Wheeler proposed adding BioNJ in Section 7. His positive-scale identity
for a frozen Q score calls for a lower bound on the sum of two corrections.
The current Rust port already uses the two smallest corrections. The
draft gives a six-taxon metric on which the maximum as printed in
Equations (6)–(7) skips the true minimum. This package implements the
all-pairs BioNJ choice through valid filters. The adjacent quadratic
FNJ-style approach solves a different search problem. [Wheeler](https://wheelerlab.org/files/NINJA2009.pdf) · [Gascuel](https://doi.org/10.1093/oxfordjournals.molbev.a025808) · [Adjacent PR #1741](https://github.com/vltanh/phylogenetics-open-questions/pull/1741)

## Running the reference and native code

Run `python3 checks/check.py` for the standard-library-only exact tests.
The code compares 1,308 rational traces with full two-matrix BioNJ and
exercises 1,170 clipped weights. A 128-taxon example visits 911 current
Q scores, compared with 349,500 scores in the full search.

The optional patch targets upstream commit
`96240cfa04f10b6bffcd09461307e0a57a4b9745`. The
[codeload archive](https://codeload.github.com/TravisWheelerLab/NINJA/tar.gz/96240cfa04f10b6bffcd09461307e0a57a4b9745)
has SHA-256 `5f5c962156a1caa32c0681ea02d8ae4fdc132aeb33d8fbd1623b5addf423fbe5`.
Extract it under scratch space, then run
`git apply --unidiff-zero /path/to/native/ninja-bionj.patch` from the
extracted source and `cargo build --locked --release`. The source lockfile
pins the Rust dependencies. The tested Rust compiler is 1.85.1.
In the patched executable pass `--bionj` and, when reading a PHYLIP
distance file, `--in_type d`. Use `--tmp_dir` for the scratch files.

The new mode uses the external-memory engine, with a resident window as
the memory budget permits. It retains the upstream floating-point storage.
It evaluates frozen candidates using the represented matrix distances
and keeps the BioNJ limb estimates. Run
`python3 checks/check.py /path/to/ninja /path/to/scratch --large`
for 25 small native comparisons, a 350-taxon case exercising frozen
candidate heaps, and the 3,072-taxon case verifying every split after
a real distance-window flush. The exact theorem uses a common fixed tie
order. Native floating-point rounding can change near-ties.

## Lean and attribution

Lean 4 v4.37.0-rc1, Mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and all transitive revisions
are pinned in the archive. Eight proofs remain unfinished. The draft
targets the algebra and filters. The global induction and native
floating-point implementation remain in the paper and checks.
Lean and Comparator compilation were deferred.

Travis J. Wheeler developed NINJA and posed the question.
Olivier Gascuel developed BioNJ. The-Anh Vu-Le directed the work.
OpenAI Codex developed and drafted the mathematics, patch, checks and
Lean targets. The patch is distributed under the included upstream license.
