# Recognizing the complete rooted-triple image of normal networks

This draft answers `francis2026.3`. A greedy peel and checked replay recognizes exactly the complete rooted-triple tables of binary normal networks without near reticulations. It returns the unique realization when it succeeds. Indexed membership and cubic display checks give \(O(n^7)\) time and \(O(n^3)\) space, independent of network level.

- [Paper](docs/paper.pdf), [TeX source](docs/paper.tex) and [mathematical and formal scope](docs/RESEARCH.md)
- [Recognizer](src/triple_image.py) and [exact synthetic checker](checks/verify.py)
- [Lean helper proofs](lean/README.md), [standalone Lean source](TripleImage-source.tar.gz) and [full archive](submission.zip)
- [Credits](docs/CREDITS.md)

The prototype uses nonnegative integer labels. Run `python3 checks/verify.py` from this directory to check the complete-table recognizer against enumerated switchings. For a subset of observed triples, see the [completion problem](../francis2026.4-incomplete-triples/).
