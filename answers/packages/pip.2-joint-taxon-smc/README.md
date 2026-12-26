# Sequential Monte Carlo for a Poisson indel tree and alignment

Each particle extends its tree by one taxon and draws an alignment row conditional on that attachment. The Poisson length factor enters the proposal normalizer. The resulting joint weight gives unbiased unnormalized estimates and posterior consistency for fixed data as the particle count grows.

- [Question](../../../questions/pip.2.json), [manuscript](docs/paper.pdf), [source comparison](RESEARCH.md) and [formal scope](docs/FORMAL_SCOPE.md)
- [Exact proposal checks](checks/verify.py), [independent finite oracle](checks/oracle.py) and [standalone source](submission/source.zip)

Run the synthetic checks with Python 3.

    python checks/verify.py
    python checks/oracle.py
    python checks/package.py --check

The Lean project is in `lean`.

    cd lean
    lake build
    lake env lean scripts/Audit.lean
