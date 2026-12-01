# Greedy and loose consensus for compressed 1-nested networks

**Claimed** for `huber2023-computing.2`. Both rules operate on the observed vertex set pairs of compressed rooted 1-nested networks with common labelled leaves. The greedy rule refines the authors’ majority network and follows a specified order on ties. The loose rule returns the intersection of all maximal compatible observed encodings. On tree input they give ordinary greedy and loose consensus. An exact search also accepts an integer budget for total lost feature support.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Command-line implementation](algorithm/consensus.py), [example](algorithm/example.json), and [independent checks](checks/verify.py)
- [Lean definitions](lean/GreedyLoose/Defs.lean), [targets](lean/GreedyLoose/Results.lean), and [Palomar sources](lean/palomar/GreedyLoose)
- [Source audit](docs/CREDITS.md) and [verification report](docs/REPORT.md)

Run `python algorithm/consensus.py algorithm/example.json --loss 1` from the package root. Each returned network gives its root, directed edges and leaf vertex indices in taxon order. Each input row may use that same network format or a list of observed set pairs. The example has three mutually obstructing features, any two of which can coexist. Run `python checks/verify.py` for the complete small-profile oracle comparison. Seven Lean proofs remain unfinished; compilation is deferred.
