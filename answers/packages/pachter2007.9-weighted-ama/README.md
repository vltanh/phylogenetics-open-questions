# Class-weighted alignment metric accuracy

Draft answer to [pachter2007.9](../../../questions/pachter2007.9.json). Fixed class weights determine whether the distance between global pairwise alignments is a metric. The minimum separation comes from a cheapest increasing alternating path, which can witness zero distance between distinct alignments. A prefix decoder minimizes expected weighted distance given match marginals.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit and Lean statement map](docs/statement-map.md)
- [Exact verifier](checks/verify.py) and [independent checks](checks/independent.py)
- [Lean sources](lean/WeightedAMA/Main.lean), [Comparator](lean/palomar/WeightedAMA/comparator.json), and [Palomar metadata](lean/palomar/WeightedAMA/formalization.yaml)
- [Standalone archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Run `python3 -B checks/verify.py` and `python3 -B checks/independent.py` with Python 3.10 or later. The reference uses integers and exact rationals. `margin(..., with_path=False)` returns the minimum value using storage proportional to the right row length. The default returns an attaining path as well.

Check the archive with `sha256sum -c SHA256SUMS` from `submission/` and extract it. From the extracted `lean/` directory, run `lake build` and `lake env lean scripts/Audit.lean`.
