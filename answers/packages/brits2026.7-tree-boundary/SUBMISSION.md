# Local package

The draft is an original proof addressing `brits2026.7`. Its model uses the Fourier coordinates in [Brits et al.](https://arxiv.org/abs/2607.12919v3), Section 2.2. The [proof map](docs/FORMALIZATION.md) records the scope of the formal statements.

## Lean entry points

- The Lake project is [lean/lakefile.toml](lean/lakefile.toml).
- The benchmark is [Challenge](lean/palomar/BoundaryTrees/Challenge.lean) and the checked implementation is [Solution](lean/palomar/BoundaryTrees/Solution.lean).
- The [Comparator configuration](lean/palomar/BoundaryTrees/comparator.json) lists public targets.
- [Formalization metadata](lean/palomar/BoundaryTrees/formalization.yaml) maps paper labels to those targets.

The [Lean archive](BoundaryTrees-source.tar.gz) contains the Lean project at `BoundaryTrees/` and the manuscript in `BoundaryTrees/docs/`. The [full archive](submission.zip) contains the Python implementation, manuscript, Lean project, checks, source archive and [manifest](MANIFEST.json). The manuscript location `docs/paper.pdf` is relative to the package root or the root of the extracted Lean project.

## Local replay

Use the [verification instructions](VERIFICATION.md). Run `python -B checks/build_submission.py` from the package root to reproduce the archives. Verify `sha256sum --check submission.zip.sha256` and compare the archive members with `MANIFEST.json`.
