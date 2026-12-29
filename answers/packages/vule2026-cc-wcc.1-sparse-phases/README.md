# When connectivity post-processing recovers sparse blocks

This partial answer gives asymptotic conditions for WCC to recover an
initially merged partition and for WCC to split a correct sparse
cluster that CC keeps. The theory uses a supplied coarsening and
independent homogeneous stochastic blocks.

- [Draft TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Exact finite checker](checks/verify.py)
- [Lean coverage](lean/README.md) and [standalone Palomar source](cluster-cuts-palomar.zip)

The choice on unknown real community structure remains open.

The critical internal threshold has a Poisson correction depending on
integer rounding. A common Gaussian draw governs quotient cuts at
equality. A symmetric critical triangle gives limiting success probability
3/4. Run `python3 checks/verify.py` for finite cut, score and boundary
checks.
