# Incremental bounds for fixed-tree alignment

Draft answer to [konagurthu2006.4](../../../questions/konagurthu2006.4.json). The solver supports fixed rooted trees with sitewise evolutionary edge costs, weighted sum-of-pairs costs, and their sum. A single global incumbent budget preserves the relevant paths through each restricted table. A star example separates overlapping triple bounds from the strongest feasible pair packing.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](SOURCE_AUDIT.md) and [Lean scope](docs/FORMALIZATION.md)
- [Reference solver](checks/tree_capacity.py), [exhaustive synthetic checks](checks/verify.py), and [independent checks](checks/independent.py)
- [Standalone archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Run `python3 -B checks/verify.py` and `python3 -B checks/independent.py`. From `submission/`, check the archive with `sha256sum -c SHA256SUMS`. After extraction, run `lake build` and `lake env lean scripts/Audit.lean` from the extracted `lean/` directory.
