# Linear-size counterexamples to leaf reconstructibility

**Question:** `erdos2019-all.2` — **Mathematical status: Claimed.**  
**Formal status:** source-reviewed, uncompiled Lean proof draft. No kernel verification is claimed.

For every number of leaves **r ≥ 4**, the proposed construction gives two nonisomorphic, simple binary phylogenetic networks with the same labelled leaf-deletion deck and

\[
|V|=10r-20,\qquad |E|=14r-30,\qquad |E|-|V|=4r-10.
\]

This would answer the linear-excess question in §5 of [Erdős, van Iersel and Jones (2019)](https://doi.org/10.1007/s00285-019-01405-9), already within the class with one internal blob. The manuscript does not claim an optimal coefficient or minimum-size examples.

## Deliverables

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean theorem library](lean/LinearCFI/Main.lean), with literal graph definitions, unrestricted graph nonisomorphism, explicit card maps, degrees, connectedness and exact counts.
- [Palomar submission instructions](SUBMISSION.md), [independent Challenge](lean/palomar/LinearCFI/Challenge.lean), [matching Solution](lean/palomar/LinearCFI/Solution.lean), and [metadata](lean/palomar/LinearCFI/formalization.yaml).
- [Repository and literature audit](docs/repository-audit.md).
- [Independent exact checks](checks/verify.py) and [recorded output](checks/verification-results.json).
- [Submission archive](submission.zip), [archive checksum](submission.zip.sha256), and [payload manifest](SHA256SUMS).

## Construction and reason it works

Use a chain of `r−2` degree-three parity gadgets. Each block has ten actual vertices, including its assigned boundary leaf or leaves. The two networks differ in the charge of the final block. Local state and port flips preserve the graph exactly when their parity matches the change of charge.

A deleted leaf releases one boundary bit. An explicit sequence of flips from that boundary to the charged block gives an involution between the two actual cards. The map fixes all surviving labels. Every leaf parent has two distinct, nonadjacent surviving neighbours, so suppression creates exactly one new simple edge; it does not merge parallel edges.

Without deletion, an arbitrary label-preserving isomorphism must fix every leaf parent. Common-neighbour and degree-three constraints then fix the first block, propagate through the chain, and force an impossible adjacency in the final block. This argument does not assume that the isomorphism preserves blocks, ports, colours, or a chosen skeleton.

The underlying gadget and even-flip parity mechanism are classical **Cai–Fürer–Immerman (1992)**, [DOI 10.1007/BF01305232](https://doi.org/10.1007/BF01305232). The claimed contribution is their explicit linear-size conversion to this ordinary leaf-deletion problem, including suppression and uncoloured graph recognition. The paper credits CFI and does not present the gadget itself as new.

## Exact scope and theorem map

The formal parameter is `m = r−4`; the vertex type is literally `Fin (m+2) × Fin 10`. `Adj` lists all edges. `LeafIso` permits any vertex bijection preserving adjacency and labels. `CardVertex` deletes the actual labelled vertex and its parent, and `CardAdj` adds precisely the suppression edge.

The `BinaryNetwork` predicate certifies simple connectedness, injective labels, degree one exactly at labels, degree three elsewhere, and that every bridge has a labelled endpoint. These are explicit sufficient conditions for the one-blob networks used here. The manuscript explains their relation to the original blob-contraction definition; a general blob-quotient implementation is not a separate formal theorem.

| Manuscript statement | Lean declarations |
|---|---|
| Theorem 1.1: every r ≥ 4 | `every_leaf_count`, `linear_counterexamples` |
| Proposition 2.1: network and counts | `binary_network`, `graph_connected`, `internal_edge_bypass`, `degree_by_label`, `vertex_count`, `label_count`, `edge_count`, `linear_excess` |
| Lemma 3.1: local deletion/switch identity | `local_card_switch` |
| Proposition 3.2: all ordinary cards | `all_leaf_cards_isomorphic`, `suppressed_edge_is_new`, `other_label_survives` |
| Proposition 4.1: uncoloured nonisomorphism | `no_leaf_iso` |

The independent Palomar Challenge and Solution expose these **15 exact targets**. Their primitive definitions and target signatures are generated from the same source text and checked for exact synchronization. The Challenge imports only Mathlib, not the proof library. Its 15 intentional target holes are separate from the proof files, which contain no source holes or added axioms.

Only the caterpillar family for r ≥ 4 is claimed. General trivalent skeletons, r = 3, optimal constants, and stronger restrictions on core edge connectivity are outside the result.

## Checks actually performed

Run from this directory:

```sh
python3 checks/verify.py
python3 checks/verify.py --source-only
```

The exact standard-library Python checks passed for r = 4, 5, 6, 7, 8:

| Leaves | Vertices | Edges | Excess |
|---:|---:|---:|---:|
| 4 | 20 | 26 | 6 |
| 5 | 30 | 40 | 10 |
| 6 | 40 | 54 | 14 |
| 7 | 50 | 68 | 18 |
| 8 | 60 | 82 | 22 |

For all ten hosts the literal table was compared with an independently constructed parity-state/port gadget graph. The checker verified degrees, connectedness, exact sizes and the absence of internal bridges. An exact individualization/refinement search, with full adjacency verification at each completed bijection, confirmed the five host pairs nonisomorphic and all **30 paired cards isomorphic**. The explicit card involutions were independently checked on every surviving vertex and edge; identical-host positive controls also passed.

The finite certificates were checked separately: **78 valid local switch cases**, **72 anchor paths**, **80 local edge bypasses**, and **80 local degree tables**. The path lists were read from the actual Lean source. These computations support the draft and catch representation errors; they do not prove the infinite family or establish Lean elaboration.

## Prior-work search

The [dated audit](docs/repository-audit.md) records main-tree, branch, PR, historical-work and literature searches. No earlier repository attempt at this question or a literature answer with linear excess was located. The original article explicitly asks this question. The known CFI background is acknowledged. Priority and the mathematics still require external review; a negative search result is not a proof of novelty.

## Pending formal and submission steps

Lean is pinned to `v4.37.0-rc1` and Mathlib to commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, with its dependency manifest included. **No Lean compilation, elaboration, kernel check, executed axiom audit, Comparator, NanoDa run, external Palomar submission or acceptance is claimed.** Instructions and reproducible configurations are in [SUBMISSION.md](SUBMISSION.md).
