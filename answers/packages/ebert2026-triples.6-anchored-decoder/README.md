# What anchored triples determine in rooted level-one networks

The result for [ebert2026-triples.6](../../../questions/ebert2026-triples.6.json) gives the level-one encoding classification. Two labelled binary level-one networks can have identical strict anchored triples, even when they have no 3-cycle. A separated shortcut-free level-one network is exactly reconstructible. In general, the anchored triples determine the result of separating hybrids, deleting shortcuts, and suppressing unary ordinary vertices. Regular level-one networks can also be recovered.

Read the [paper](docs/paper.pdf), [TeX](docs/paper.tex), and [research notes](docs/RESEARCH.md). Run `python -B checks/verify.py` here for exact arc-based LCA checks on every binary network through five leaves and on nonbinary instances. The binary decoder takes cubic time in the leaf count.

The [standalone archive](submission.zip) includes the manuscript, exact decoders, checks, and pinned Lean package. Lean verifies the root-sector universality test, the attachment equality criterion, and transport of strict anchored comparisons. The manuscript proves block decomposition, graph normalization, recursive reconstruction, and the encoding and complexity theorems.

Ebert, Lindeberg, and Hellmuth gave the question and definition. Hellmuth, Lindeberg, and Moulton studied the related non-strict and full LCA relations.
