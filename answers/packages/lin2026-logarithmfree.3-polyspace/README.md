# Polynomial space for logarithm-free minimum quartet inconsistency

This draft answers `lin2026-logarithmfree.3`. For a complete unweighted quartet table on $n$ taxa and a budget $k$, the deterministic search returns an unrooted witness if there is a binary tree with at most (k) disagreements. It uses polynomial space and runs in $2^{O(k^{1/4})}+n^{O(1)}$ time. The result keeps the time bound in Lin's Theorem 1.1.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Reference implementation](polyspace_mqi.py), [five-taxon example](examples/five-taxa.json), and [verification results](checks/results.json)
- [Lean draft](lean/PolyspaceMQI/Main.lean) and [standalone Palomar archive](submission/palomar-submission.tar.gz) with [SHA-256](submission/SHA256SUMS)

Run with Python 3.11 or later and the standard library.

```sh
python3 polyspace_mqi.py examples/five-taxa.json
python3 checks/verify.py
```

Supply exactly one quartet `[a,b,c,d]` for every four-taxon subset, meaning the split `ab|cd`. The output gives the rooted tree on the remaining taxa and the anchor to attach at its root. The singleton case has no anchor. The example has optimum two and no fully consistent anchored triplet table prior to coloring.

The reference enumerates weak colorings lazily, reconstructs the class trees, and minimizes exact quartet score by balanced-cluster substitution. It includes brute-force comparisons for every complete five-taxon quartet table and for constrained merges with overlapping restrictions. It is a correctness reference and uses direct $O(n^4)$ scans for charges.

The Lean draft states balanced cluster existence, enumeration by intersections, grafting and cost addition, placeholder counting, and the exponent inequalities. The full recursion, running-space argument, and anchored witness construction are proved in the manuscript. Seven Lean theorem bodies remain unfinished. Lean and Comparator compilation were deferred.

Chuang-Chieh Lin posed the question. The-Anh Vu-Le directed the draft with OpenAI Codex assistance.
