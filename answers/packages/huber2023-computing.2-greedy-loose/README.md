# Greedy and loose consensus for compressed 1-nested networks

The greedy rule extends a protected compatible system in the supplied feature order. The loose rule takes the intersection of all maximal compatible observed systems. Both reduce to the corresponding tree consensus rules. The package includes a budgeted search for compatible systems with bounded omitted support. [Manuscript](docs/paper.pdf)

Run `python algorithm/consensus.py algorithm/example.json --loss 1` from the package root. Each input may use observed set pairs or a compressed network with its root, directed edges and leaf vertex indices in taxon order. Run `python checks/verify.py` for exhaustive comparison with the feasible systems in small profiles.

Lean proves the obstruction test, both consensus characterizations and compatibility of the default majority seed. [Proof scope](docs/REPORT.md) · [Source archive](palomar-source.zip)
