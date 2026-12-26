# Certified anchor corridors for fixed-time MCALIGN2 decoding

Partial answer to [`mcalign2.2`](../../../questions/mcalign2.2.json). AVID-style maximal matches propose a corridor. A first-exit likelihood bound certifies the unrestricted Viterbi score or causes the corridor to expand. A separate strict bound can certify that a proposed paired column is present in every optimum. A cap based on suffix letter histograms takes only three evaluations of the possible remaining pair count.

The reference program supports the duration states and no-opposite-gap rule of the original pair HMM. Its tests include a fixed Jukes–Cantor model on the original Figure 1 transition graph and deliberately misleading exact anchors. The figures refer to synthetic tests and arithmetic cell counts. Historical software integration, fitted-parameter runtime and the separate divergence-time search remain open.

```sh
python3 checks/verify.py
python3 checks/package_submission.py
(cd submission && sha256sum --check SHA256SUMS)
```

The package includes TeX, PDF, source notes, Python and standalone Palomar sources pinned to Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The eight theorem proofs remain unfinished. Lean and Comparator execution were deferred.
