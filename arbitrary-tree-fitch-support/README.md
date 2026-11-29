# Extremal Fitch root support over all rooted binary trees

The draft *When Fitch root-support counts stabilize and how tree shape changes the minimum* asks for the worst topology on \(n\) leaves when an \(r\)-state character is chosen to force one specified state as the unique Fitch root estimate. The project gives an exact uniform polynomial-time algorithm. It returns the value, an extremal tree and a coloring attaining its minimum. [Draft paper](paper.pdf) · [TeX source](paper.tex) · [Original complete-tree problem](https://doi.org/10.1007/s11538-017-0354-6) · [Arbitrary-topology question in that draft](../steel1995.1-fitch-minimum-support/paper.pdf)

For \(n\ge2\), every tree admits a witness with two copies until \(n=2^{\lfloor r/2\rfloor}+2^{\lceil r/2\rceil}\). At that order the maximum becomes three. The unique extremal shape, up to exchanging children, joins perfect trees of heights \(\lfloor r/2\rfloor\) and \(\lceil r/2\rceil\). For three states the exact maximum at 64 leaves is nine.

Each tree is summarized by the least target support for every upper bound on the size of its target-containing root message. In the enumeration branch each row contains at most \(n^2\) such vectors, uniformly in the alphabet. The worst-case bound for a deterministic comparison dictionary is \(O(n^6\log^4(n+1)+\log(r+1))\) bit operations with logarithmic random-access costs. The reference implementation uses a Python dictionary and can optionally discard coordinatewise dominated vectors.

## Formal correspondence

| Lean source | Machine-checked result |
| --- | --- |
| [SupportPlans.lean](SupportPlans.lean) | Extract a target-containing plan from an actual coloring. Realize a plan on its original rooted shape with any prescribed message of its stated width. Characterize feasible singleton-root budgets. |
| [ProfileEnumeration.lean](ProfileEnumeration.lean) and [CappedProfiles.lean](CappedProfiles.lean) | Enumerate exactly the attainable cost vectors at each leaf count. Prove the least cost is attainable, prove the universal upper bound, and attain the extremum on a particular tree. The optimized binary merge tests one right cap per left cap. |
| [TwoTips.lean](TwoTips.lean) and [PhaseBoundary.lean](PhaseBoundary.lean) | Characterize two-copy support by the two minimum child depths. Determine the first obstructing size, its extremal shape and its exact value. |
| [ProfileBounds.lean](ProfileBounds.lean) and [UniformAlgorithm.lean](UniformAlgorithm.lean) | Integer power bounds, stars-and-bars encoding and an explicit bound of \(n^2\) on every actual capped table row for inputs requiring enumeration. |
| [Frontier.lean](Frontier.lean) | Retaining only maximal profiles at every merge preserves the maximum singleton cost. |

Theorems use the namespace `FitchExtremum` or its child `FitchExtremum.Profiles`. [Audit.lean](Audit.lean) lists the declarations. The bit-operation analysis and numerical table appear in the manuscript. The Python program independently implements the recurrence proved in Lean.

## Reproduction

From this directory, using its pinned Lean toolchain and Mathlib revision, run

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 profiles.py 64 3 --frontier
python3 verify_profiles.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~

[profiles.py](profiles.py) prints the optimum and a nested character tree. State zero is the target. [verify_profiles.py](verify_profiles.py) enumerates literal leaf characters on all small unordered shapes, compares the complete capped profile sets, and checks the returned witnesses. It also covers a one-state alphabet and an alphabet with more than \(10^{99}\) states.
