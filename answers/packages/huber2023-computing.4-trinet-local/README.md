# Local consensus from trinets of compressed 1-nested networks

The polynomial rule extends Bryant’s local consensus tree to compressed 1-nested networks. It preserves each unanimous informative trinet and recovers a unanimous input. A separate rank-capped rule minimizes the number of additional informative trinets. Its ordinary decision problem is NP-complete, and complete trinet encodings give exact algorithms.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Polynomial solver](algorithm/local.py), [exact small-instance solver](algorithm/optimum.py), and [sample profile](algorithm/example.json)
- [Verification scope](docs/REPORT.md), [primary sources](docs/CREDITS.md), and [standalone verification archive](submission.zip)

Run `python algorithm/local.py algorithm/example.json` from the package root. The graphs use the compressed convention, with leaf vertex order specifying the taxa. Use `python algorithm/optimum.py algorithm/example.json` to enumerate the minimum-information networks in a small instance. The exact program enumerates valid network encodings. The manuscript's time bounds use the published complete trinet decoder.

Run `python checks/verify.py` and, with the pinned NetworkX dependency in [requirements.txt](requirements.txt), `python checks/independent.py`. In `lean/`, run `lake build` and `lake env lean scripts/Audit.lean`. The [registered statements](lean/palomar/TrinetLocal/formalization.yaml) specify the kernel-checked conclusions and their structural premises.
