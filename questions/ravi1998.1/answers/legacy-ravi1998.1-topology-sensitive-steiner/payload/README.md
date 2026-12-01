# Partial: topology-dependent guarantees for leaf-subset Steiner labeling

This directory addresses **`ravi1998.1`**, the 1998 question asking for the performance of Ravi and Kececioglu's Steiner-labeling algorithm beyond regular trees. It supplies a topology-dependent guarantee for the original algorithm on trees whose branching fits its median-subset budget. The question remains **Partial**: sharp ratios and budgets below the required branching are unresolved.

The algorithm already existed: choose one exact median for every subset of at most `p` input leaf occurrences, then optimize the tree labeling over those candidates. Our result analyzes that same candidate optimum for arbitrary fixed choices among tied medians. It uses actual subsets of leaf occurrences; it never repeats an occurrence to simulate a weighted median. Repeated sequence values at different leaves are permitted.

**Formal status:** the Lean files are a complete, source-reviewed **uncompiled draft**. No elaboration, kernel replay, Comparator, NanoDa, or executed axiom audit is claimed. The canonical library and Solution contain no intentional admissions. The independent Challenge has twelve deliberate placeholders. See [STATUS.md](STATUS.md), [FORMAL_SCOPE.md](FORMAL_SCOPE.md), and [the independent review](INDEPENDENT_REVIEW.md).

## Result and practical certificate

For a rooted tree, give every root edge coefficient `1`. At a nonroot internal vertex `v` with `d_v` children, its outgoing-edge coefficient is

`B_v = 1 + (1 + B_parent) / d_v`.

When every internal child count is at most `p`, the exact candidate optimum is at most the sum of these coefficients times the corresponding edge lengths of **any reference labeling**. The proof constructs a genuine candidate labeling by finite sampling and extracts an outcome below its mean. The maximum coefficient is therefore an approximation certificate.

The consequences include:

- If nonroot internal child counts lie in `[d,p]`, with `d ≥ 2`, the factor is at most `(d+1)/(d−1)`. Neither regular degrees nor equal depths are needed. The root is exempt from the lower bound.
- At depth `h` in the coefficient recurrence, the envelope is `(d+1−2/d^h)/(d−1)`. Constant degree `d` gives equality in this recurrence. This is not a claim of sharpness for the algorithm.
- Splitting any edge covers unrooted trees of maximum internal degree at most `p+1`. Removing the added root preserves admissibility and cannot increase cost. Existing internal vertices of degree at most `p` are also eligible roots.
- A traversal evaluates one rooting; searching all eligible roots takes `O(|V|²)` arithmetic operations. The candidate set and its optimum are unchanged, so this search needs no further median calculations or sequence alignments.

The original regular-tree constant is credited to [Ravi–Kececioglu (1998)](https://doi.org/10.1016/S0166-218X(98)00079-1). The certificate tool also retains the published leaf-labeling bound `2(1−1/k)` from [Wang–Jiang–Lawler (1996), Lemma 1 and Theorem 3](https://doi.org/10.1007/BF01955679). That external bound is not re-formalized or claimed as new here.

For a path of three internal vertices, with all remaining neighbors leaves:

| Internal degrees | Leaves | Budget `p` | Best topology certificate | Known leaf certificate |
| --- | ---: | ---: | ---: | ---: |
| 4–5–4 | 9 | 4 | 11/6 | 16/9 |
| 4–5–4 | 9 | 5 | 5/3 | 16/9 |
| 5–6–5 | 12 | 5 | 8/5 | 11/6 |
| 5–6–5 | 12 | 6 | 3/2 | 11/6 |

The first row shows why the old bound must be retained. The `5–6–5`, `p=5` example improves the certificate from `11/6` to `8/5` on a genuinely nonregular tree.

## Files

| File | Purpose |
| --- | --- |
| [docs/paper.pdf](docs/paper.pdf), [source](docs/paper.tex) | Self-contained research manuscript with the exact scope and proof |
| [lean/SteinerTopology/](lean/SteinerTopology/) | Finite tree, literal candidate set, constructed finite law, full proof draft |
| [lean/palomar/SteinerTopology/](lean/palomar/SteinerTopology/) | Independent Challenge, Solution, Comparator configuration, metadata |
| [checks/certify.py](checks/certify.py) | Exact rational topology-certificate CLI |
| [checks/example.json](checks/example.json), [certificate](checks/example-certificate.json) | Twelve-leaf example with certificate `8/5` |
| [checks/verify.py](checks/verify.py), [results](checks/results.json) | Independent exact finite experiments and candidate dynamic programs |
| [RESEARCH.md](RESEARCH.md) | Repository exclusion search, literature findings, novelty limits |
| [FORMAL_SCOPE.md](FORMAL_SCOPE.md) | Statement correspondence and explicit external boundaries |
| [PALOMAR.md](PALOMAR.md) | Submission layout and deferred verification instructions |

## Run the certificate and source checks

From this directory:

```sh
python3 checks/certify.py checks/example.json
python3 checks/verify.py
python3 lean/scripts/sync_interfaces.py --check
```

The first command needs only the standard library and a JSON tree. The independent checker passed 6,399 sampled labelings, 864 boundary-potential instances, 216 exact candidate optimizations, 189 finite-depth instances, 224 rooting-invariance instances, and 7,908 candidate subsets. These finite checks support the implementation and proof design; they do not establish the unrestricted theorem.

The standalone Palomar interfaces use twelve mathematical targets, not a larger collection of bookkeeping lemmas. Their definitions and signatures are generated directly from the canonical sources; the static synchronization check does not invoke Lean.

## Remaining work

The result does not handle a fixed small subset budget below the relevant branching, determine the sharp ratio on every topology, or settle the separate triple-median problem `ravi1998.2`. Published binary-tree approximation schemes are separate results and can be stronger. The repository search found no earlier substantive package for `ravi1998.1`; an existing `ravi1998.2` note only screened it. Literature priority for the explicit recurrence remains subject to specialist review.

The package follows the requested `fischer2025-perfect.3-fixing-taxon-extremum` layout. It is prepared for downstream formal verification and Palomar submission; it has not been externally submitted or accepted.
