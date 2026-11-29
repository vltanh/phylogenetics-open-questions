# Certified stopping bounds for PAM on ultrametric reference trees

Question [`matsen2013-closest-leaf.3`](https://doi.org/10.1093/sysbio/syt044) asks when the
PAM heuristic for reference-leaf selection gets trapped in a suboptimal local minimum.
This directory addresses the complete **leaf-supported ultrametric dendrogram class**,
with arbitrary tree size, nonnegative leaf masses, and every selected-set size.
The unrestricted question remains open here.

## Result

Let `C(S)` be the weighted sum of distances to a closest selected leaf. If every one-leaf
replacement improves `C(S)` by at most `epsilon`, then every same-size competitor `O` satisfies

```text
C(S) <= C(O) + |S \ O| * epsilon.
```

Thus an exact one-swap local optimum is global. For nonnegative `epsilon`, the more convenient
bound is `k * epsilon`. If objective evaluations have a certified uniform absolute error `eta`,
the reported-score gap is at most `|S \ O| * (epsilon + 2 eta) + 2 eta`.

The proof derives actual nearest-leaf costs from height-monotone dendrogram distances, rewrites
them as a nonnegative laminar hit valuation, and proves transfer and exchange inequalities by
induction. It does not assume an exchange property for the ADCL objective.

## Scope and prior work

This is a certified application of established laminar discrete-concavity theory
([Murota 2003](https://doi.org/10.1137/1.9780898718508),
[Murota 2016](https://doi.org/10.22574/jmid.2016.12.005)), with a direct proof and a
quantitative PAM stopping certificate. Fast exact ultrametric clustering algorithms already exist
([Draganov et al., 2025](https://proceedings.neurips.cc/paper_files/paper/2025/hash/ba1293b663ddd4a29c6854e4d3bf766a-Abstract-Conference.html)).
We do not claim a first exact ultrametric optimizer or a new general discrete-concavity theorem.

The formal model places demand on leaves. Nonclock trees, arbitrary interior placements, and a
necessary-and-sufficient characterization of all PAM traps are not settled by this package.
For finite interior placements on a clock tree, a promising next step is a node-demand version
of the same laminar representation; that extension is not claimed here.

## Paper and proof map

The draft is [`docs/paper.pdf`](docs/paper.pdf), with source [`docs/paper.tex`](docs/paper.tex).
The definitions are copied verbatim into the independent Palomar Challenge; the Solution restates
every Challenge theorem exactly and imports the proof library.

| Paper result | Lean declarations |
| --- | --- |
| Global stopping certificate; exact local-to-global guarantee | `adcl_global_gap`, `adcl_global_gap_card`, `adcl_local_is_global` |
| Actual minimum over selected leaves | `nearest_spec` |
| Objective/coverage identity and weight nonnegativity | `coverage_identity`, `coverage_nonnegative` |
| Surplus transfer and balanced exchange | `surplus_transfer`, `balanced_exchange` |
| General laminar valuation certificate | `local_global_gap` |
| Uniform evaluation-error bound | `perturbed_global_gap` |
| Dendrogram strong triangle inequality | `leafDistance_ultra` |

## Verification status

**Kernel verification is pending.** Local attempts were blocked by memory pressure: even a
two-line import of `Mathlib.Data.Real.Basic` did not complete in the available runtime.
The source proofs contain no `sorry`, `admit`, extra axioms, or `native_decide`; this source
check is not a substitute for compiling them. The only intentional holes are the Challenge's
11 theorem statements.

The independent exact-rational program passed 21 deterministic instances with 2–8 leaves,
1,503 selections, and 52,701 equal-cardinality competitor comparisons. It checks the actual
distance-matrix objective, coverage identity, quantitative bound, and terminal PAM optimality.
This finite check complements the intended unrestricted formal proof; it does not prove it.

## Reproduce

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/check_alignment.py
lake env lake comparator --config=palomar/UltrametricPAM/comparator.json
cd ..
python3 checks/verify.py
cd docs
latexmk -pdf paper.tex
```

Lean and Mathlib are pinned at `v4.37.0-rc1`. Comparator uses the standard permitted axioms
`propext`, `Quot.sound`, and `Classical.choice`, with NanoDa enabled. It needs working bubblewrap
support. No sandbox check has been disabled.

## Use the reference algorithm

From this directory, the exact implementation can be imported directly:

```python
from fractions import Fraction
from checks.verify import certificate, pam

dist = [[0, 2, 6], [2, 0, 6], [6, 6, 0]]
mass = [Fraction(1, 3)] * 3
print(certificate(dist, mass, {0, 1}))
selected, final_certificate, swaps = pam(dist, mass, {0, 1})
# selected = {1, 2}; cost = 2/3; final gap_bound = 0.
```

`certificate` checks the ultrametric, nonnegative-mass, and exact-rational input
hypotheses. It reports the current cost, maximum positive swap gain, the bound
`k * max_gain`, and a best improving swap. `pam` repeats strict improving swaps
until the bound is zero. The implementation deliberately scans the full
neighborhood; the faster known exact algorithms are cited above.

## Layout

```text
docs/paper.tex, paper.pdf          draft manuscript
lean/UltrametricPAM/Defs.lean      explicit hierarchies and selections
lean/UltrametricPAM/Exchange.lean  transfer, exchange, and global-gap proof
lean/UltrametricPAM/Metric.lean    genuine distance bridge and ADCL bounds
lean/palomar/UltrametricPAM/      Challenge, Solution, comparator, metadata
lean/scripts/                    axiom audit and definition/statement checks
checks/verify.py                  exact-rational reproducer and PAM routine
```

The project path for a future Palomar submission is
`matsen2013-closest-leaf.3-ultrametric-pam/lean`. Submission should wait for successful
kernel compilation and statement comparison. The manuscript and code were generated with AI
assistance and have not received independent human mathematical review.
