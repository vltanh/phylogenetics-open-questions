# Total lines of descent at a finite horizon

**Literature + Claimed · tavare1984.5.** Watterson's old/new partition law determines the distribution Tavaré asked about in 1984. Each distinct surviving reference-time ancestor and each more recent mutation family counts once. The paper gives a finite mixture of independent Bernoulli sums for the total, the probability that specified labels are identical by descent, and an exact Wasserstein distance to the limiting Ewens count, including its leading exponential coefficient. [Original question, §10](https://doi.org/10.1016/0040-5809(84)90027-3) · [Watterson's partition law](https://doi.org/10.1016/0040-5809(84)90025-X) · [Griffiths, Eq. (2.29)](https://doi.org/10.1239/aap/1151337077) · [Draft paper](docs/paper.pdf)

The evaluator computes a rational approximation to the whole family count distribution with a certified total-variation error. It uses nonnegative Poisson and rank-mixture weights, works at zero mutation or zero elapsed time, and needs linear working storage. The API returns exact fractions; the command displays approximate probabilities and the exact error bound.

```sh
python3 checks/family_counts.py 5 2/3 1/2 --tolerance 1/10000
python3 checks/verify.py
```

The independent check on labelled active and frozen partitions compared 128 distributions, identity probabilities and Wasserstein distances. A second series checked 18 refinements of the truncation tolerance. [Reference evaluator](checks/family_counts.py) · [Independent check](checks/verify.py)

**All twelve original targets pass** the pinned Lean 4.37.0-rc1 build, exact-target axiom audit and Comparator using NanoDa and Lean default kernels. The enforcing whole-library audit checks 57 declarations, including private/generated helpers, with only `propext`, `Quot.sound` and `Classical.choice`. The thirteen original public/private theorem/lemma signatures and all definitions are preserved; one lexical whitespace correction is documented in the [verification report](docs/VERIFICATION.md). The targets cover the conditional rank polynomial, no-freeze probability, optimality of the monotone coupling, finite mixture identity, telescoped coefficient, and two truncation inequalities. The paper supplies the continuous-time waiting-time argument and invokes standard exponential race, thinning and convergence results. [Formal proofs](lean/FamilyCount/Laws.lean) · [Comparator](lean/palomar/FamilyCount/comparator.json) · [Palomar metadata](lean/palomar/FamilyCount/formalization.yaml)


The published distribution answers the original further-work question and
is credited as **Literature/Solved**. The exact Wasserstein distance,
leading coefficient and certified evaluator remain our **Claimed**
extension. Formal checking does not change that unpublished status.
The continuous-time process construction, stochastic limit and evaluator
refinement/complexity are manuscript arguments beyond the finite Lean
core. [Verification and source scope](docs/VERIFICATION.md) ·
[Standalone reproduction](SUBMISSION.md).
