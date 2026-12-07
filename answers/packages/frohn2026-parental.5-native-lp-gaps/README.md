# Integrality gaps of the parental and softwired parsimony relaxations

The literal parental and softwired LP relaxations have unbounded gaps on binary normal, time-consistent tree-child networks with binary characters. The sharp binary-character softwired ratio for $n\ge3$ leaves is $2\lfloor n/2\rfloor$. Level-one parental instances attain exponential gaps in the number of reticulations. The manuscript gives the corresponding general upper bounds, and a binary example outside the tree-child class with positive integer optima and zero relaxations. [Manuscript](docs/paper.pdf), [Source locators](SOURCE_AUDIT.md)

Install the pinned requirements with `python3 -m pip install -r checks/requirements.txt`, then run `python3 -B checks/verify.py`. The checker evaluates rational witnesses against the native rows and also compares numerical LP and integer optima on the small fixtures.

Lean proves the exact common zero-relaxation example, including both integer optima. It proves the local lower-bound inequalities for a reticulation with a labelled leaf child in each native program. Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`. The global gap and ratio statements have manuscript proofs and Lean specifications in `NativeParsimonyLP.OpenGoals`.
