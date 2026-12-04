# Estimating departure from a molecular clock

This draft resolves the estimation question in the original K2P plus
gamma setting using the published all-parameter identifiability
theorem. It gives new finite sequence bounds and explicit limits to
what can be learned without control of distances or rate distributions.

- [Draft TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Exact rational checker](checks/verify.py)
- [Draft Lean](lean/README.md) and [standalone Palomar source](clock-stretch-palomar.zip)

The finite rates assume known model parameters. The full probability
arguments and five statement proofs remain outside the verified Lean
work. Lean and Comparator compilation were deferred.
