# Fossil observation likelihood for an absolute tree scale

Partial answer to `paml4.1`. A fixed relative-time tree shape and a registry of
independent Poisson fossil surveys give a joint sequence and fossil
likelihood. The method handles interval ages and searches with no finds.
The draft gives concave maximum likelihood and a finite-sample
scale interval. Unknown tree shape, uncertain fossil placement and
dependent surveys remain open.

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](docs/SOURCES.md) and [credits](docs/CREDITS.md)
- [Lean statements](lean/FossilClock/Results.lean) and [Palomar source](SUBMISSION.md)

Run `python3 checks/verify.py` to reproduce the synthetic checks.
