# ECToBlob quartet conditions under common and correlated inheritance

The manuscript establishes the quartet conditions for common inheritance and for correlated inheritance on the generic no-hard-anomaly domain. Its sign-free cut criterion also applies generically in anomalous regimes. The explicit positive-length family fails the directional T1 condition at every correlation below one.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Sources and verification](docs/RESEARCH.md)
- [Exact quartet evaluator](src/quartet.py) and [synthetic checks](checks/verify.py)
- [Lean package](lean/README.md) and [standalone archive](SUBMISSION.md)

Run `python -B checks/verify.py` for the rational quartet calculations. The evaluator computes the first-coalescence quartet law on supplied ancestral networks with binary hybrids.
