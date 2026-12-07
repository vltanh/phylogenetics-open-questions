# A leaf-conditioned Markov chain for the TKF91 star alignment posterior

A chosen leaf supplies a reversible TKF91 proposal for the ancestral word on a fixed star. The remaining branches determine the acceptance ratio. Independently refreshing branch traces gives a stationary projection to the marked survivor and newborn paths of the generative star model.

- [Question](../../../questions/miklos2002.3.json), [manuscript](docs/paper.pdf), [sources](RESEARCH.md) and [formal scope](docs/FORMAL_SCOPE.md)
- [Exact branch checks](checks/verify.py), [independent marked-path checks](checks/marked_oracle.py) and [standalone Lean source](palomar-source.zip)

Run the synthetic checks with Python 3.

    python checks/verify.py
    python checks/marked_oracle.py
    python checks/package.py --check
