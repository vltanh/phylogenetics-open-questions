# Recognizing the NELP certificate for canonical network inference

**Question:** `pardi2015.2`. **Status:** partial research result, source-reviewed Lean draft.

NELP means that no two distinct weighted directed paths with the same endpoints
have the same total length. Pardi and Scornavacca use it to guarantee uniqueness
of canonical networks within the NELP class.

The main result is an exact complexity boundary for checking that certificate:
**NELP recognition is coNP-complete even when the underlying graph is a rooted
binary caterpillar, there are no topological reticulations, and every edge has
at most two positive integer lengths.** This uses the source's generalized
finite length-set representation and the published NP-completeness of positive
Equal-Subset-Sum. It does not claim hardness for ordinary single-length trees.

## Deliverables

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Lean definitions](lean/NelpRecognition/Defs.lean),
  [caterpillar reduction](lean/NelpRecognition/Caterpillar.lean), and
  [root-only counting](lean/NelpRecognition/Counting.lean).
- [Exact reference algorithms](checks/nelp.py) and
  [independent literal-graph checks](checks/verify.py).
- [Palomar Challenge](lean/palomar/NelpRecognition/Challenge.lean),
  [Solution](lean/palomar/NelpRecognition/Solution.lean),
  [Comparator configuration](lean/palomar/NelpRecognition/comparator.json), and
  [metadata](lean/palomar/NelpRecognition/formalization.yaml).
- [Selection, source review and parked conjecture](RESEARCH_LOG.md).

## What is proved

For a positive integer vector `a`, give spine edge `i` the two lengths
`{1, 1 + a[i]}`, attach a private leaf to every nonterminal spine vertex, and
attach two leaves at the end. Every internal vertex has outdegree two.

Every weighted path is specified by its endpoints and the spine edges choosing
their second length. This network has NELP **if and only if all subset sums of
`a` are different**, equivalently if and only if the positive Equal-Subset-Sum
instance has no disjoint nonempty witness. The proof covers every pair of
endpoints, not just the two terminal paths used to produce a counterexample.

For arbitrary rooted integer-length DAGs, a single topological DP from the root
computes each path-length multiplicity capped at two. Its complexity is
`O((N + Q)(D + 1))` word operations and `O(N(D + 1))` words, where `Q` counts
edge-length options and `D` is the longest weighted root-path length. A second
routine returns an explicit pair of colliding paths using predecessor pointers.
The capped recurrence is formalized; the topological Python implementation and
its runtime accounting are separate reviewed reference code. Naive evaluation
of the Lean fuel-unrolled specification does not have the table's runtime.

## Verification and limits

- Exact checks passed on **1,365 caterpillars**, **120 additional rooted DAGs**,
  **212,628 endpoint pairs** and **540,516 subset pairs**. All returned witnesses
  were checked against the literal weighted edge lists.
- Eighteen Challenge/Solution statements and their shared definitions align.
  Intentional proof holes occur only in the independent Challenge.
- Lean is pinned to `v4.37.0-rc1` and Mathlib to
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- **No Lean compilation, kernel verification, executed axiom audit, Comparator
  or NanoDa run is claimed.** These are complete source-reviewed proof drafts.
- The graph path representation, generic adjacency-to-walk correspondence,
  external Equal-Subset-Sum hardness theorem and complexity-class bookkeeping
  are described explicitly in the paper. No missing bridge is hidden in an
  assumed theorem hypothesis.

This is a partial advance on canonical inference: it gives an exact certificate
test and a worst-case barrier. It does not supply a complete network-search
method, and the unrestricted multivalued canonical-form conjecture
`pardi2015.1` remains open. The existing one-sided separation lemma already
implies a singleton-length competitor case, recorded with attribution.

## Reproduction

Executed checks, requiring only Python's standard library:

```sh
python checks/verify.py
python lean/scripts/verify_sources.py
```

Paper:

```sh
cd docs
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

Prepared commands for a later formal check; these were **not executed**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/NelpRecognition/comparator.json
```

The Palomar project path is `pardi2015.2-nelp-recognition/lean`. The package is
prepared for submission review; no external submission or acceptance is claimed.

## Sources and attribution

Pardi--Scornavacca's [2015 paper](https://doi.org/10.1371/journal.pcbi.1004135)
and its supplement supply the canonical-network model and NELP framework.
The [2019 correction](https://doi.org/10.1371/journal.pcbi.1007137) concerns
typesetting. Equal-Subset-Sum hardness is due to
[Woeginger--Yu (1992)](https://doi.org/10.1016/0020-0190(92)90226-L);
the positive-input convention and cited complexity result were checked in
[Mucha et al. (2019)](https://doi.org/10.4230/LIPIcs.ESA.2019.73).
The dynamic-programming ingredients are classical. The proposed contribution
is the exact restricted NELP characterization and its integration with the
canonical-inference question. External mathematical and priority review remain
outstanding. This draft was prepared with GPT-6 Astra Pro / OpenAI Codex.
