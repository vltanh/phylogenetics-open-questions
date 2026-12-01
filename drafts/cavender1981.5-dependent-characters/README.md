# Exact parsimony tests with dependent groups of characters

**Claimed · cavender1981.5.** Cavender asked for a biologically motivated alternative to independence between characters. He gave the example of correlated teeth and claws reflecting one adaptation. The manuscript treats prespecified groups of traits that may share an activation pattern or developmental cause. It gives an exact finite-sample test for the same topology rejection region and a class of positively dependent characters for which the original independent-character calibration still applies. [Original paper, pp. 218, 224 and 228](https://doi.org/10.1016/0025-5564(81)90087-0)

For a proposed true quartet let N₀ count support for it, and N₁,N₂ count support for the two alternatives. The printed rejection region is the union max(N₁,N₂) − N₀ > r. Inside each prespecified group we allow any joint law. Conditional on all earlier groups, only a one-character bound on support for a wrong split is required. The sharp cap is 1/4 for ordinary characters and 1/3 for a fixed sample of nonconstant characters. The latter sampling design conditions directly on variation. Cavender's separate equations for an estimated unknown total sample size use a different experiment.

A backward recurrence computes the worst-case rejection probability in O(N²) arithmetic operations. Every extremal policy can be realized using genuine stationary binary quartet marginals on the same true tree. A group whose wrong-support count is conditionally dominated by the corresponding binomial retains the independent calibration. A cyclic activation example exhibits positive correlation between the neighboring wrong-support indicators while retaining that exact count law.

The existing repository draft for question 1981.4 established a conditional single-character bound and a selected-winner calibration with dependence on previous individual observations. This package uses the displayed original rejection of a fixed null and allows unrestricted dependence within a group. Grouped character resampling and the general concave-envelope method are credited in the [manuscript](docs/paper.pdf). [Editable paper](docs/paper.tex)

## Reproduce

```sh
python3 checks/verify.py
python3 checks/calibrate.py
```

The calculator reports exact rational worst-case tails for 30 ordinary characters and the smallest gap meeting a 5% threshold. In Cavender's example r = 13 means a gap of at least 14. Treating every character as a separate module gives probability 0.00818; fifteen arbitrary pairs give 0.05960. For one unrestricted 30-character module it rises to 15/28. These are null model probabilities.

The tests compare 400 hulls to direct two-point optimization, 184 complete calibrations to a recursive extremal-law oracle, and all optimizing policies to independent forward probability propagation. They also examine 192 one-character corner laws, the closed forms for a single module and singleton modules, and the exact four-character neighbor probability.

## Lean and Palomar

The [proof draft](lean/DependentQuartets/Bounds.lean) accompanies ten uncompiled [benchmark statements](lean/palomar/DependentQuartets). Six proof bodies are written. Four explicit obligations cover the five-edge corner expansion, the sharp adaptive-module theorem, the count-domination theorem and the one-module closed form. The corresponding proofs are in the paper. The metadata, source structure, benchmark names and synchronized definitions were checked. Compilation and kernel verification are pending.
