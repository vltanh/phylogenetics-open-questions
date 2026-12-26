# Contact edges and borrowing events

This is a partial answer to the linguistic perfect-network question.
The draft proves a conflict between minimizing network contacts and
minimizing borrowing events. It gives an exact score and contact-budget
frontier on a fixed genetic tree with terminal contacts.

- [Draft TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Exact checker](checks/verify.py)
- [Lean coverage](lean/README.md) and [standalone Palomar source](loan-criteria-palomar.zip)

Earlier contacts, optimization over genetic trees and empirical selection
of objective weights remain open.

In the six-leaf example with positive multiplicity $t$ on the middle
character, minimizing contacts costs $2t+2$ borrowing events. A third
contact reduces this to $t+2$. The ratio approaches two.

Run `python3 checks/verify.py` for the independent displayed-tree and
component computations. The [Solution](lean/palomar/LoanCriteria/Solution.lean)
proves the normalized scoring formula and the finite budget bounds.
