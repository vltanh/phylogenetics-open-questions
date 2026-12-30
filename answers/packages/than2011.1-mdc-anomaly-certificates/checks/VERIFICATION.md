# Independent exact calculations

Run from the package root with Python 3.11 or later and assertions enabled.

```sh
python3 -B checks/verify.py
python3 -B checks/zones.py
python3 -B anomaly.py examples/local.json --census --axis a b c d
```

## Separate constructions of the distribution and the score

[coalescent.py](coalescent.py) enumerates ordered choices of unordered pairs on labeled gene forests. It combines repeated forests by multiplicity, using the partial-fraction weight for each prescribed sequence. [anomaly.py](../anomaly.py) instead integrates the waiting equations successively, propagates counts of pure, other and completed lineages for each target, and minimizes by splits. It fixes the first bit of a subset on one side of each split, so both child orders count as one topology.

[verify.py](verify.py) calculates the five-leaf witness on the full set of rooted labeled gene trees. For each gene and candidate topology it compares the clade formula with reconciliation by paths between least common ancestors. It checks normalization, positive probabilities, the four-leaf sampling law at rational inputs, global optimality of the rival, local margins and the ideal law after substitution. The [witness values](results.json) give the exact scores and the sorted NNI gaps.

## Sign and geometry checks

[zones.py](zones.py) compares every target weight with the full history distribution on examples ranging from singleton trees through a block replacement. It checks all candidate scores, optimality and tie counts, local gaps and edge profiles. A four-leaf caterpillar with survival $9/10$ on the three-leaf clade attains an optimal tie at cherry survival $25/78$. The checks cover points on both sides of that tie. For the block replacement, subtracting the success law from the full six-leaf distribution gives a nonnegative residual with the prescribed mass. The code tests the quantitative gap inequalities under that full distribution.

Every labeled species topology on five leaves is tested against the full distribution at rational survivals assigned by the clade masks. The checks compare the reported minimizing tree with the actual minimum. They test both sides and the equality case of a local and a nonlocal boundary at $z=9/10$, in both cherry orders. They vary the stem and cherry survivals separately and test uniqueness under inward changes to the cherries.

For the balanced clade with an outgroup, contrasts are affine separately in the cherry survivals $x,y$, with powers $0,1,3,6$ in the survival $z$ above the balanced clade. Evaluating the full histories at each $(x,y)$ corner and $z=0,1/3,1/2,1$ determines the polynomials exactly. The Bernstein test compares every distinct nonreference topology with zero or with a member of the family $J,J',P,P'$ in the [paper](../docs/paper.pdf). Nonnegative coefficients suffice for weak inequalities. Strict positivity in the interior follows if some coefficient is positive.

For the axis option, [the calculator](../anomaly.py) interpolates clade costs at positive rational survivals in the sparse power basis, propagates their coefficients over splits and returns candidate costs minus the reference. Each output vector is indexed by the listed exponents. The checks evaluate the resulting polynomials away from the interpolation nodes and compare their multiplicities with the directly enumerated score differences.

See [verification](../VERIFICATION.md) for the proof build, axiom audit, kernel checks and package integrity.
