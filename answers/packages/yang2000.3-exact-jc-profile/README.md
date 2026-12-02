# Exact likelihood regions for JC69 clock triples

The test determines when the star or a resolved rooted triple is maximum likelihood, including ties and whether the optimum occurs at finite branch lengths. It works on every nonempty count vector from the five JC69 pattern classes. A real-frequency characterization expresses each fixed-total slice by one threshold in the largest equal-pair count.

- [Draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and PR audit](docs/sources.md)
- [Exact classifier](checks/classify.py), [verification](checks/verify.py) and [observed results](checks/results.json)
- [Lean draft](lean/ClockJC/Core.lean) and [standalone Palomar source archive](palomar-source.zip)

Use a Python environment with the pinned dependencies in [requirements.txt](checks/requirements.txt).

    python -m pip install -r checks/requirements.txt
    python checks/classify.py 48 1 0 0 151
    python checks/verify.py

The five input values are the constant count, the three equal-pair counts in order 12, 23, 31, and the all-distinct count. A strictly better resolved supremum can occur at infinite length. The report gives the finite-attainment flags separately.

The draft Lean project represents the score polynomials, the star and edge conditions, the projected critical values, attainment and the slice threshold. Its projection statements take algebraic data from the resultant construction. The manuscript gives the degree bound for that construction, and the Python implementation performs real algebraic lifting and comparisons. Fourteen proofs are unfinished. Lean and Comparator compilation were deferred.

Ziheng Yang posed the question. Benny Chor, Michael D. Hendy, Sagi Snir, María Emilia Alonso and Ernesto Álvarez supplied the prior calculations. The repository contributors prepared this package with OpenAI Codex (GPT-6) assistance.
