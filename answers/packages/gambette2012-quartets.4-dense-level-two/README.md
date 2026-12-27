# Dense quartet consistency is NP-complete at level two

The draft answers [gambette2012-quartets.4](../../../questions/gambette2012-quartets.4.json) and [gambette2012-quartets.5](../../../questions/gambette2012-quartets.5.json) for positive dense quartet input. The decision problem is NP-complete at level cap two for both general and simple witnesses, even when each four-set lists at most two quartets. A reconstruction algorithm fixed-parameter tractable in the level would decide the level-two slice in polynomial time. The proof does not treat higher level caps individually or inputs with exactly one quartet per four-set.

Graph colors determine the three arms of a theta. The anchor quartets force the required central blob and a common order on the arms supplies a filler for every four-set.

- [Manuscript](docs/paper.pdf), [TeX](docs/paper.tex), and [sources](docs/SOURCES.md).
- `python checks/verify.py` checks disjoint paths, anchor arrangements, and the graph coloring construction.
- `python checks/independent.py` independently checks the circular-order criterion and compares it with the disjoint-path checker.
- [Lean scope](docs/FORMALIZATION.md) and [standalone archive](palomar-submission.zip).
