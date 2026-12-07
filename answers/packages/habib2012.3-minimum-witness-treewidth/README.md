# Minimum witness treewidth for positive rooted triplets

For positive rooted triplets on at least two taxa, the minimum treewidth of a displaying network is one for tree-compatible inputs and two otherwise. The value is the same for raw and moral graphs and for tree-based witnesses. The published universal ladder has moral treewidth two and moral pathwidth at most three. Its level is optimal for the full triplet table and grows with the number of taxa. [Manuscript](docs/paper.pdf)

Lean proves the exact arc count from the binary degrees, the resulting forest obstruction, and elementary implications for raw and moral decomposition bags. The manuscript proves the full width dichotomy and certifies both ladder decompositions. [Proof scope](docs/REPORT.md) · [Source archive](palomar-source.zip)

Run `python checks/verify.py` to check the width certificates, switchings and positive triplet solver. The function `witness(n, observations)` accepts taxa numbered from zero and triplets with the outgroup last.
