# Certified stopping bounds for PAM on ultrametric reference trees

Question [`matsen2013-closest-leaf.3`](https://doi.org/10.1093/sysbio/syt044) asks when the
PAM heuristic for reference-leaf selection gets trapped in a suboptimal local minimum.
This package proves that **every one-swap local optimum is global on clock trees**, for
leaf demand and arbitrary **finite interior placements**, with nonnegative masses,
arbitrary tree size, and every feasible selected-set size. The unrestricted nonclock
question remains open here.

## Result

Let `C(S)` be the weighted sum of distances from demand points to their closest selected
reference leaf. If every one-leaf replacement improves `C(S)` by at most `epsilon`, then
any same-size competitor `O` satisfies

```text
C(S) <= C(O) + |S \ O| * epsilon.
```

For nonnegative `epsilon`, the simpler bound is `k * epsilon`. Setting the maximum positive
swap gain to zero certifies global optimality. If objective evaluations have a certified
uniform absolute error `eta`, the reported-score gap is at most
`|S \ O| * (epsilon + 2 eta) + 2 eta`.

The proof derives actual nearest-leaf costs from height-monotone dendrogram distances,
rewrites them as a nonnegative laminar hit valuation, and proves transfer and exchange
inequalities by induction. It imposes no exchange assumption on ADCL.

For interior placements, an anchor leaf `a` and height parameter `r >= 0` define

```text
D(a, r; j) = max(r, d(a,j)) - r/2.
```

This is the distance from the point at height `r/2` above the tips on the anchor's path
toward the root. Ordinary reference-tree points have `r` at most the root's dendrogram
height; larger values represent a stem above the root and contribute a constant cost.
Clipping node heights to `max(height-r, 0)` gives another ultrametric on the same hierarchy,
and `D` is its leaf distance plus `r/2`. The code proves anchor independence, attainment
and minimality for nonempty selections, and an exact laminar representation for finite
sums of placement layers. It uses these explicit coordinates; it does not construct a
separate graph/path realization or parse a Newick tree.

## Scope and prior work

This is a certified application of established laminar discrete-concavity theory
([Murota 2003](https://doi.org/10.1137/1.9780898718508),
[Murota 2016](https://doi.org/10.22574/jmid.2016.12.005)), with a direct proof and a
quantitative PAM stopping certificate. Fast exact ultrametric clustering algorithms
already exist ([Draganov et al., 2025](https://proceedings.neurips.cc/paper_files/paper/2025/hash/ba1293b663ddd4a29c6854e4d3bf766a-Abstract-Conference.html)).
We do not claim a first exact ultrametric optimizer or a new general discrete-concavity theorem.

Nonclock trees, arbitrary continuous placement measures, and a necessary-and-sufficient
characterization of all PAM traps are not settled here. Singleton layers encode arbitrary
finite individual placements; repeated heights and any finite number of layers are allowed.

## Paper and proof map

The draft is [`docs/paper.pdf`](docs/paper.pdf), with source [`docs/paper.tex`](docs/paper.tex).
The proof-free definitions in `Defs.lean` are copied verbatim into the independent Palomar
Challenge under identical imports. The Solution restates all 22 Challenge theorems exactly.

| Paper result | Lean declarations |
| --- | --- |
| Theorem 1.1: leaf-demand certificate | `adcl_global_gap`, `adcl_global_gap_card`, `adcl_local_is_global` |
| Lemma 2.1: actual selected-leaf minimum | `nearest_spec` |
| Lemma 2.2: objective/coverage identity | `coverage_identity`, `coverage_nonnegative` |
| Lemmas 3.1–3.2: transfer and exchange | `surplus_transfer`, `balanced_exchange` |
| Theorem 3.3: laminar certificate | `local_global_gap` |
| Lemma 4.1: placement geometry and minimum | `leafDistance_clip`, `placementDistance_eq_clip`, `placementDistance_anchor_invariant`, `placementNearest_spec` |
| Lemma 4.2: finite-placement representation | `layerCost_eq_minima`, `placement_coverage_identity`, `placementWeights_nonnegative` |
| Theorem 4.3: finite-placement certificate | `placement_global_gap`, `placement_global_gap_card`, `placement_local_is_global` |
| Corollary 5.1: uniform scoring error | `perturbed_global_gap`, `placement_perturbed_global_gap` |

## Verification status

**All verification gates passed** in
[CI run 46272193806](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46272193806),
job 141375374395, commit `74094d206a2c5ba45cc818c33313e755451f3684`.
The library and all 22 Challenge/Solution statements compiled. The enforced axiom audit
checked 403 library declarations and 46 named main/Solution targets. Independent exact
computations and import/definition/statement alignment passed. The Palomar comparator
confirmed all 22 targets; both NanoDa and Lean's default kernel accepted the exported
solution, ending with `Your solution is okay!`.

The audit rejects axioms outside `propext`, `Quot.sound`, and `Classical.choice` for every
library declaration and named target. There are no `sorry`, `admit`, extra axioms, or
`native_decide` in the library or Solution. The only intentional holes are the Challenge's
22 statements.

Exact-rational checks passed 21 leaf-demand instances with 2–8 leaves, 1,503 selections,
and 52,701 equal-cardinality comparisons, plus 12 finite-placement instances with 2–7
leaves, 492 selections, and 9,396 comparisons. They compare direct distances with coverage,
check the full swap-gap bound, and verify terminal PAM optimality.

## Reproduce

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/check_alignment.py
lake comparator --config palomar/UltrametricPAM/comparator.json
cd ..
python3 checks/verify.py
cd docs
latexmk -pdf paper.tex
```

Lean and Mathlib are pinned at `v4.37.0-rc1`. The comparator needs bubblewrap and
`nanoda_bin` on `PATH`; CI builds NanoDa commit
`8de7e0c4ed3052745a7f8725164efd9e76d84c56` from
[`ammkrn/nanoda_lib`](https://github.com/ammkrn/nanoda_lib) with Rust 1.90.0.
NanoDa and sandbox checks remain enabled.

## Use the reference algorithm

From this directory:

```python
from fractions import Fraction
from checks.verify import certificate, pam, placement_certificate, placement_pam

dist = [[0, 2, 6], [2, 0, 6], [6, 6, 0]]
mass = [Fraction(1, 3)] * 3
selected, final_certificate, swaps = pam(dist, mass, {0, 1})
# selected = {1, 2}; cost = 2/3; final gap_bound = 0.

# Triples are (anchor leaf, dendrogram height r, nonnegative mass).
placements = [(0, Fraction(1), Fraction(2, 3)), (2, Fraction(3), Fraction(1, 3))]
print(placement_certificate(dist, placements, {0, 1}))
selected, final_certificate, swaps = placement_pam(dist, placements, {0, 1})
```

The certificate functions verify ultrametric distances, nonnegative masses/heights, and
exact-rational inputs. They return the cost, maximum positive swap gain, bound
`k * max_gain`, and a best improving swap. Both PAM functions repeat strict improving
swaps until the bound is zero. The implementation scans the full neighborhood; faster
known exact algorithms are cited above.

## Layout

```text
docs/paper.tex, paper.pdf             draft manuscript
lean/UltrametricPAM/Defs.lean         all independent definitions
lean/UltrametricPAM/Exchange.lean     transfer, exchange, global gap
lean/UltrametricPAM/Metric.lean       leaf-distance and ADCL proofs
lean/UltrametricPAM/Placements.lean   finite interior-placement proofs
lean/palomar/UltrametricPAM/          Challenge, Solution, comparator, metadata
lean/scripts/                       enforced axiom and alignment checks
checks/verify.py                     exact arithmetic and reference algorithms
```

Palomar project path: `matsen2013-closest-leaf.3-ultrametric-pam/lean`.
The draft and code were generated with AI assistance and received AI cross-review;
independent human mathematical and novelty review remains outstanding.
