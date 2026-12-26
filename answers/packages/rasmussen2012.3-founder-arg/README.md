# A founder-conditioned ancestral recombination graph on a locus tree

The model retains the dated DLCoal locus-tree law and traces chromosomes carrying finite ordered site masks. Each daughter component is conditioned on one carrier at its duplication. A finite-state bridge gives exact event traceback and a conditional error bound for truncating virtual events. Zero crossover rates recover the original DLCoal gene genealogy for full-mask samples.

- [Question](../../../questions/rasmussen2012.3.json), [manuscript](docs/paper.pdf), [source comparison](docs/SOURCES.md) and [formal scope](LEAN.md)
- [Exact finite replay](checks/verify.py), [independent labelled oracle](checks/oracle.py) and [standalone Lean archive](palomar-source.zip)

Run the synthetic checks and verify the source archive with Python 3.

    python checks/verify.py
    python checks/oracle.py
    python checks/package.py --check

The Lean project is in `lean`.

    cd lean
    lake build
    lake env lean scripts/Audit.lean
