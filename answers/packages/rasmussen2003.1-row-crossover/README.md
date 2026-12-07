# Row crossovers for the Rasmussen–Krink profile-HMM swarm

Uniform and multiple-point masks copy whole transition and emission rows in the raw breeding step. Row masks are exactly the scalar masks that commute with normalization for every valid pair of parents. A graph test decides whether every fixed mask gives a child that reaches the terminal almost surely and returns a failing mask when one exists.

- [Question](../../../questions/rasmussen2003.1.json), [manuscript](docs/paper.pdf), [sources](RESEARCH.md) and [formal scope](docs/FORMAL_SCOPE.md)
- [Reference replay](checks/verify.py), [independent oracle](checks/oracle.py) and [standalone Lean source](submission/palomar-source.tar.gz)

Run the synthetic checks with Python 3.

    python checks/verify.py
    python checks/oracle.py
    python checks/package.py --check
