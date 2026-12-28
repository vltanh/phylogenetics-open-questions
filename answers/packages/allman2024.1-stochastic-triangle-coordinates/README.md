# Exact stochastic coordinates for phylogenetic three-cycles with shared cut edges

[Manuscript](docs/paper.pdf) · [Source](docs/paper.tex) · [Lean statements](lean/palomar/TriangleCoordinates/Challenge.lean) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

On a fixed network the search uses three ratios per selected triangle and a weight per distinct incident cut edge. It eliminates one scalar per cycle, even when adjacent triangles share a cut. Under single-cycle factorization the stochastic CF image and all attainable objective values are preserved.

## Local and full CF searches

For a three-cycle with two sampled taxa in each incident block, the polynomial map of [Allman, Baños, Garrote-Lopez and Rhodes (2024)](https://doi.org/10.1007/s11538-024-01339-4) has seven biological parameters. The six scaled CF entries are attainable precisely when the data pass the basic checks and a bounded scalar sign test, including the roots at which a hybrid edge has length zero. Recovery gives the whole stochastic fibre. The fibre can contain both an isolated point and a separate interval.

For the network search, each shape determines possible gains at the incident edges. A shared weight must be strictly below the product of the gains at its endpoints. A scalar supremum transmits each subtree's constraint to its parent. The [example](checks/shared.json) has a sharp threshold of $25/36$ for the common weight. Even though either end separately can sustain $3/4$, the common edge cannot.

The metric domain has positive finite tree lengths, finite nonnegative hybrid lengths and positive inheritance probabilities. The full network result assumes the single-cycle factorization of Allman et al. (2024), Proposition 12, on formal real variables at every selected triangle. Unchanged parameters range independently. The chart gives every lift of each search point. Different search points can still generate identical CFs.

This addresses the stochastic parameter searches at three-cycles in Section 6 of the cited paper. It leaves other cycle types and statistical consistency of a topology estimator outside the claim.

## Exact rational input

```sh
python3 -m pip install -r checks/requirements.txt
python3 -B checks/recover.py --parameters 1/3 1/2 2/3 3/4 4/5 1 1 --orientations
python3 -B checks/forest.py checks/shared.json
```

The [local solver](checks/recover.py) accepts `--parameters g x l1 l2 l3 h1 h2` or `--coordinates a b c d e f`. The six coordinates are three times the repeated CF entries on the respective block patterns AABB, AABC, ABBC, ABCC, AACC and BBCC. The `--orientations` option tests the possible hybrid placements in this local model.

The [forest solver](checks/forest.py) takes a JSON object. In `shapes`, each row gives the ratios $a/(bc),e/(bd),f/(cd)$ at a cycle. In `edges`, each row begins with a weight, followed by the incident endpoints. Give each endpoint as a pair of the zero-based cycle index and the string `"A"`, `"B"` or `"C"`. Use every endpoint exactly once. Shared cuts must form a forest. Fractions may be supplied as strings. The output lists normalized radii, cycle parameters and physical edge probabilities in input order. Irrational values use Z3's exact algebraic expressions.

## Verification

Lean proves the local image and both inverse identities, polynomial degree and root bounds, a finite sign test, a fibre with an isolated point, the normalized chart, an exact shared-edge threshold, network lifts, objective and maximizer preservation, and the forest recursion.

The formal model starts from Proposition 36(a) and assumes Proposition 12 for the full CF map. The manuscript interprets these formulas under the network multispecies coalescent and explains why shared cuts form a forest. Lean takes a covering plan as input. Graph decomposition, root isolation software and performance of any optimizer lie outside the kernel proof.

See [credits](docs/CREDITS.md) for sources and attribution.
