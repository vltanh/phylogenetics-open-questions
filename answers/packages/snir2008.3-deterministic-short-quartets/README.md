# Budgeted short quartet selection on a guide tree

Answer to snir2008.3. The selector returns the B smallest guide diameters in quadratic preprocessing time plus the number of selected quartets for the original unit-edge guide. Positive weighted guides add a logarithmic factor to preprocessing. A midpoint histogram calibrates a budget to the original expected sample size on a unit-edge guide.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Python implementation](checks/short_quartets.py) and [exhaustive checks](checks/check.py)
- [Lean definitions](lean/ShortQuartets/Defs.lean) and [Lean proofs](lean/ShortQuartets/Main.lean)
- [Palomar metadata](lean/palomar/ShortQuartets/formalization.yaml) and [standalone source archive](submission/palomar-submission.tar.gz)

From the package root, run these commands.

    python3 checks/check.py
    python3 checks/package_submission.py
    (cd submission && sha256sum -c SHA256SUMS)

The selector accepts distinct integer vertex IDs and positive weights, given as triples [vertex, vertex, length] in the edges field of a JSON object. List each undirected edge once. The degree-one vertices are the taxa. Give weights as integers or strings for exact rational arithmetic. For example, the following command prints 100 selected quartets and includes each internal edge's representative. Omit the option for an unconstrained budget.

    python3 checks/check.py guide.json 100 --representatives

The Python checks compare the ordered stream, budget selection and diameter histograms with exhaustive enumeration. The Lean build verifies the metric midpoint test, unique emission, exact threshold selection, mandatory-budget optimality and center counts. The model takes the geodesic data of a binary tree and a complete diameter-ordered stream as hypotheses where needed. The manuscript proves the graph realization, algorithmic bounds and representative coverage.

    (cd lean && lake build && lake env lean scripts/Audit.lean)
