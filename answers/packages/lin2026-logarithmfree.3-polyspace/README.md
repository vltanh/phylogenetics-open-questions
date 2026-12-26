# Polynomial space for logarithm-free minimum quartet inconsistency

For a complete unweighted quartet table on $n$ taxa and a disagreement budget $k$, the deterministic search returns a binary witness if one exists. It uses polynomial space and runs in $2^{O(k^{1/4})}+n^{O(1)}$ time.

- [Manuscript (PDF)](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Reference implementation](polyspace_mqi.py), [five-taxon example](examples/five-taxa.json), and [verification results](checks/results.json)
- [Lean proofs](lean/PolyspaceMQI/Main.lean) and [standalone source archive](submission/palomar-submission.tar.gz) with [SHA-256](submission/SHA256SUMS)

Run with Python 3.11 or later and the standard library.

```sh
python3 -B polyspace_mqi.py examples/five-taxa.json
python3 -B checks/verify.py
```

Supply exactly one quartet `[a,b,c,d]` for every four-taxon subset, meaning the split `ab|cd`. The output gives the rooted tree on the remaining taxa and the anchor to attach at its root. The singleton case has no anchor.

The reference streams weak colorings, reconstructs the class trees and minimizes quartet cost by balanced-cluster substitution. It computes charges by direct scans of the quartet table. The checks compare decisions and scores against exhaustive trees, including merges with overlapping restrictions and blocks of original taxa.

Lean checks balanced clusters, coverage, grafting under restriction, additive scores, placeholder counts and the fourth-root inequalities. The recursion, space bound and anchored witness construction appear in the manuscript.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/PolyspaceMQI/comparator.json
```
