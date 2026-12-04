# Verification

Run from this package directory with Python 3.10 or newer.

```sh
python checks/verify.py
python checks/build_archive.py
sha256sum -c palomar-source.sha256
```

The verifier constructs display-tree graphs, computes each outgroup through rooted ancestry, and enumerates joint candidate networks independently of the solver. It checks 24 synthetic profile optimizations, including exact trinet masks, failed compatibility and constrained hybrid choices. The check evaluates 10,932 exhaustive network scores, 6,300 individual finite-length log bounds and 6,300 finite upper factors, plus one full unsmoothed upper-envelope optimization. It exhaustively verifies the unique standalone optimum and exact joint likelihood ratio (20511149/702464) of the four-taxon example.

The Lean draft states the nonnegative first-exit and complementary-arm optimality lemmas, finite upper probability and score bounds, smoothed finite log gap, grid regret and numeric obstruction ratio. The graph interpretation of outgroups, curvature calculation, complexity bound and direct rooted-tree enumeration are in the paper and reference. Eight Solution proofs remain unfinished. The Challenge and Solution targets match as source text. Lean and Comparator were deferred.
