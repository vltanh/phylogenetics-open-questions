# Exact quartet charge tables for the logarithm-free MQI algorithm

This draft answers `lin2026-logarithmfree.4`. It gives a deterministic $O(n^4)$ preprocessing algorithm for Lin's colored merge, exact $O(t^4)$ charge queries for $t$ classes, and a closed form for the number of unordered valid transitions. The score and the optimum witness agree with the original dynamic program.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Reference implementation](fast_charges.py), [20-taxon input](examples/merge.json), and [verification results](checks/results.json)
- [Lean draft](lean/FastQuartetCharges/Main.lean) and [standalone Palomar source](submission/palomar-submission.tar.gz) with [SHA-256](submission/SHA256SUMS)

The reference accepts a complete quartet table and a forest of fixed disjoint class restrictions. Each quartet `[a,b,c,d]` means the split `ab|cd`. The class trees are nested pairs of children and partition the taxon set after removing the supplied anchor. The returned rooted merge is the unrooted witness after reattaching the anchor. Run with Python 3.11 or later and the standard library.

```sh
python3 fast_charges.py examples/merge.json
python3 checks/verify.py
python3 checks/benchmark.py
```

The fixed-class dynamic program is the computational core of the anchored algorithm. The manuscript gives its integration and its effect on the complete running-time bound. The reference uses a dictionary for the directory of charge tables. The theoretical deterministic bound uses direct addressing.

Six Lean theorem bodies remain unfinished. The Lean draft covers the charge polynomial, subtree-sum identity, table-size inequality, transition counts, and translation of the initial colors. The full data-structure and integration arguments remain in the manuscript. Lean and Comparator compilation were deferred.

Chuang-Chieh Lin posed the question. The-Anh Vu-Le directed the draft with OpenAI Codex assistance.
