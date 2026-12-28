# Reticulation ambiguity and sharp level-1 bounds

The [manuscript](docs/paper.pdf) defines the conditional entropy of the route in a finite rooted DAG given its terminal leaf. It gives a local flow formula and a sharp prefix construction for binary level-1 networks, including the normal subclass. The [literature note](../fischer2023-balance.8-published-network-indices/README.md) covers published endpoint, cophenetic and Sackin results. [TeX source](docs/paper.tex)

The [verification report](docs/REPORT.md) gives the scope of the Lean declarations and the finite calculation. Run `python3 -B checks/ambiguity.py`. In `lean`, run `lake build` and `lake env lean scripts/Audit.lean`.
