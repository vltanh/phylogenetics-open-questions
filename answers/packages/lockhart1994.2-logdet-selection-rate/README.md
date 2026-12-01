# Rate of convergence of LogDet neighbor joining

**Claimed for independent identically distributed sites, a fixed taxon set and a fixed alphabet.** Lockhart et al. asked how rapidly repeated application to longer sequences produces a single topology. They distinguished this target from recovery of the generating phylogeny. The paper gives a bound for the population choice of neighbor joining under an arbitrary joint site-pattern law, and an observed-data certificate that can abstain. A complementary exact finite-type calculation handles deterministic ties, singular pair tables and multiple joining orders for the same topology. [Original question, p. 610](https://doi.org/10.1093/oxfordjournals.molbev.a040136) · [Paper](docs/paper.pdf) · [LaTeX](docs/paper.tex)

Atteson’s safety radius and Daskalakis, Mossel and Roch’s concentration of LogDet distances already supply quantitative recovery guarantees for suitably resolved model trees. Eickmeyer and colleagues established the geometry of NJ joining cones. Massingham and Goldman studied confidence intervals for individual LogDet distances, and Kong derived the falling-factorial correction for a count-table determinant. Our claim concerns the arbitrary-site-law topology calculation, its observed-data rule and the finite-length topology-error estimate. [Atteson](https://doi.org/10.1007/PL00008277) · [Daskalakis, Mossel and Roch, Lemma 1](https://arxiv.org/abs/0801.4190) · [Eickmeyer et al.](https://doi.org/10.1186/1748-7188-3-5) · [Massingham and Goldman](https://doi.org/10.1093/molbev/msm160) · [Kong, Theorem 5.1](https://arxiv.org/abs/1911.00272)

The signed product of state-permutation signs on groups of k sites has expectation k! times the pair determinant. Its average over groups equals k! times the empirical determinant after a common finite-sample correction. This correction leaves all NJ joins unchanged. Independent groups bound the error of the signed statistic, and the exact distance from the population dissimilarity vector to its nearest strict joining boundary converts this into a topology error bound. The four-taxon complementary pairs have identical score forms, and the algorithm stops at three active taxa. Distinct joining orders may yield the same tree, so the bound based on a single strict trace can be conservative.

The paper also constructs two distinct, full-support binary quartet laws with every population pair determinant positive. Their target splits differ, yet they can be made arbitrarily hard to distinguish at any fixed length.

## Calculation

[rate.py](checks/rate.py) computes a trace certificate and can enumerate the exact multinomial topology-error probability at small sample size and support. The finite-data confidence procedure uses rational score, margin, and exponential-bound tests. Its confidence level is fixed before inspecting the data. For example, this call certifies split 01|23 at level 99% and returns the smaller side.

```python
from fractions import Fraction
from checks.rate import certified_tree

counts = {
    (0, 0, 0, 0): 300_000,
    (1, 1, 1, 1): 300_000,
    (0, 0, 1, 1): 100_000,
    (1, 1, 0, 0): 100_000,
}
assert certified_tree(counts, 4, 2, Fraction(11, 10), Fraction(1, 100)) == ((0, 1),)
```

## Verified Lean and standalone package

All seventeen original targets pass the pinned full build and all three Comparator kernels: Lean, con-ron and NanoDa. An enforcing audit checks all 168 public/private package declarations and permits only `propext`, `Classical.choice` and `Quot.sound`. There are no library proof holes or project axioms. The concentration proof follows the manuscript's random-permutation, independent-block, Jensen and exponential-Markov argument; the iid count-law and determinant-statistic bridges are proved explicitly. [Definitions](lean/LogDetRate/Defs.lean) · [Concentration](lean/LogDetRate/Concentration.lean) · [Proofs](lean/LogDetRate/Main.lean) · [Challenge](lean/palomar/LogDetRate/Challenge.lean) · [Solution](lean/palomar/LogDetRate/Solution.lean) · [Audit and scope](docs/AUDIT.md)

The Lean statements use finite families of linear joining guards. They prove the NJ score and reduction formulas, sharp guard-ball criterion and probability bounds, but do not construct an entire recursive NJ tree algorithm. The manuscript and Python implementation connect those guards to topology, tie handling and whole-tree enumeration. The Python program is checked independently, rather than extracted from Lean. This is a claimed theoretical answer for LogDet neighbor joining under the stated independent-site model; it is not a rate for arbitrary dependence between sites or for every possible LogDet tree-selection algorithm.

| Manuscript | Lean scope |
| --- | --- |
| 1. Joining trace | Score, reduction, exact ball criterion, pendant and merged shifts |
| 2. Signed statistic | Population identity, every-sample identity and exact concentration bound |
| 3. Error and certificate | Population and observed-data probability guarantees derived from signed concentration |
| 4. Finite-type rate | Multinomial normalization, likelihood ratio, modal type and two-sided mass bounds |
| 5. No uniform rate | Explicit quartet laws, all six pair determinants, positivity and common-component estimator lower bound |

From this directory run `python3 checks/verify.py`. The program verifies 156 exact determinant identities and tests the topology bound, singular or tied inputs, certification, abstention and small-sample enumeration against ordered samples. To build Lean, run `cd lean && lake build && lake env lean scripts/Audit.lean`. The audit rejects any nonstandard axiom, including `sorryAx`, throughout the library and Solution.

[submission.zip](submission.zip) contains the standalone package, including the pinned Lean project, manuscript/PDF, metadata and exact computational checker. Run `python3 checks/package.py --check` to verify it. The Lake root is `lean/`; the Comparator configuration and metadata are `palomar/LogDetRate/comparator.json` and `palomar/LogDetRate/formalization.yaml` relative to it. See [submission instructions](SUBMISSION.md) and [contributions](docs/CREDITS.md). No external registry submission, acceptance or human specialist endorsement is claimed.
