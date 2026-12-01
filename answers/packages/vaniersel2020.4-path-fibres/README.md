# Finite path cores and infinite distance fibres

**Claimed for vaniersel2020.4.** At every level bound of at least three, a finite test classifies all networks with given shortest distances or complete path-length multisets. If an accepted path gluing has a degree-two internal vertex, there are infinitely many realizations. Otherwise the accepted saturated graphs, deduplicated up to label-preserving isomorphism, are exactly the fibre. A single such network is identifiable. [TeX](docs/paper.tex) · [PDF](docs/paper.pdf)

The manuscript gives a polynomial bound on the order of a competing network for shortest distances on explicit graphs. The full-multiset certificate uses the expanded observation as part of the input. A polynomial edge-deletion test can detect infinite ambiguity directly. The full enumeration has no polynomial-time guarantee. The source allows a cut edge with a leaf-empty side. A separate result bounds full-multiset realizations when every edge must lie on some simple path between taxa. [Definition 2.1, pp. 4–5, and question on p. 28](https://doi.org/10.1016/j.aam.2020.102075)

## Run the finite classifier

The reference implementation accepts ordered upper-triangular rows, each containing a singleton shortest distance or a full list of path lengths. It prints the number of labelled-isomorphism classes, or the string “infinite”. It is intended for small examples. With the optional JSON field `exact` set to true, competitors must attain the specified level.

```sh
echo '{"n":2,"k":3,"mode":"full","rows":[[2]]}' | python checks/fibres.py
python -B checks/verify.py
```

Huber et al.’s leaf-on-every-generator-side theorem gives an earlier sufficient test. The selected-path realization paper supplies the initial path-position construction. Full observation checking, the finite/infinite classification and the certificate bounds are the contributions here. [Huber et al., Theorem 1](https://doi.org/10.1016/j.dam.2021.09.026) · [Selected-path source](https://github.com/vltanh/phylogenetics-open-questions/tree/8276f52aa5b02d7dc7a948aee4567b011e0b5359)

The [source bridge](docs/AUDIT.md) records the mathematical scope and checks. The [standalone Lake project](lean/lakefile.toml) carries six unfinished Lean proofs. Lean compilation was deferred. OpenAI Codex (GPT-6) developed the manuscript, reference classifier, finite checks and formalization draft with the Formal Phylogenetics project’s catalogue and existing packages. Human mathematical review remains pending.
