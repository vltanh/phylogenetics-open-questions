# Local consensus from trinets of compressed 1-nested networks

**Claimed** for `huber2023-computing.4`. The polynomial rule extends Bryant’s local consensus tree on arbitrary rooted tree profiles. It preserves each fully agreed informative induced trinet and recovers a unanimous compressed network. A second exact rule extends the minimum-triplet local consensus objective, with NP-completeness and parameterized bounds for recovering all optimal networks. The two tree definitions are distinct.

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Polynomial solver](algorithm/local.py), [exact small-instance solver](algorithm/optimum.py), and [sample profile](algorithm/example.json)
- [Finite verification](checks/verify.py), [verification report](docs/REPORT.md), and [sources](docs/CREDITS.md)
- [Lean definitions](lean/TrinetLocal/Defs.lean), [targets](lean/TrinetLocal/Results.lean), and [Palomar source](lean/palomar/TrinetLocal)

Run `python algorithm/local.py algorithm/example.json` from the package root. Input and output graphs use the compressed source convention. Leaf vertex order supplies the taxon labels 0 through n−1. Run `python algorithm/optimum.py algorithm/example.json` to enumerate the minimum-information networks in a small instance. The exact program enumerates valid encodings directly. The paper's parameterized algorithm invokes the published dense trinet decoder. Eight draft Lean proofs remain unfinished; compilation is deferred.
