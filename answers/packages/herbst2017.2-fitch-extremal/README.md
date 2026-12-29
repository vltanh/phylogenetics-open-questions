# Minimum tip support for a Fitch ancestral state

[Draft paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Lean theorem](Fitch/OutputSet.lean) · [Algorithms](fitch.py)

On a complete binary tree of height *h*, let the alphabet have *r = 2p − 1* states, with *p ≥ 2*. Write *h = kp + j*, where *0 ≤ j < p*. The fewest tips that can carry a state *a* while Fitch parsimony uniquely assigns *a* to the root is

$$\left\lceil 2^k(1+j/p)\right\rceil.$$

For a specified root set of size *s* containing *a*, evaluate the same formula at `max(0, h + 1 − s)`. The set is feasible if `s ≤ min(r, 2^h)`. With five states and 256 tips the exact singleton minimum is seven. The root call for an observed site depends on placement and on the other letters.

Steel and Charleston proposed a doubling recurrence in 1995. Herbst and Fischer proved the corrected three-state case and stated an even-alphabet recurrence in 2017. The [even-alphabet follow-up](../steel1995.1-fitch-minimum-support) proves that recurrence after a computable transient and corrects the preprint’s starting height. The paper derives the complete odd formula, proves that eventual exact doubling holds precisely when *p* is a power of two, and supplies the full initial block for even alphabets. [1995 paper](https://doi.org/10.1007/BF02460622) · [2017 paper](https://doi.org/10.1007/s11538-017-0354-6)

## Use

Python 3.10+ and the standard library suffice. This evaluates the 256-tip example.

~~~sh
python3 fitch.py count 5 8
~~~

For an arbitrary topology, `fit` returns a least-cost tip assignment giving the specified root set. State 0 is focal. Each tip supplies `[nonfocal_cost, focal_cost]`. Costs may be rational strings, and `null` forbids a choice. The run takes O(nr²) arithmetic operations for *n* vertices. Save the following as `tips.json` and run `python3 fitch.py fit tips.json`.

~~~json
{"states":3,"children":{"root":["x","clade"],"clade":["y","z"]},
 "tips":{"x":[0,4],"y":[0,3],"z":[0,1]},"root_set":[0]}
~~~

The optimum costs five and uses state 0 at `x` and `z`. This calculation models observations that distinguish one state from the other letters collectively.

For a fully observed DNA site, `audit` preserves the identities of all letters. It reports the ordinary Fitch root set, then the least-cost edits that break a unique focal call or exclude that state. Each tip has unit edit cost by default. The optional `weights` mapping accepts nonnegative rational costs or `null` to fix a tip. Save the following as `site.json` and run `python3 fitch.py audit site.json`.

~~~json
{"alphabet":"ACGT","children":{"root":["x","y"]},
 "tips":{"x":"A","y":"A"},"focal":"A"}
~~~

One edit breaks uniqueness and two exclude A. The calculation uses at most 225 child-set pairs per fork for DNA. A returned `null` for a goal denotes infeasibility. A zero optimum means the observations already meet the goal or zero-price edits suffice.

## Reproduce

Lean and mathlib are pinned to 4.19.0. Run from this folder.

~~~sh
lake exe cache get Mathlib.Data.Finset.Card
lake build
python3 check.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
~~~

| Result | Verification |
|---|---|
| Odd-alphabet singleton threshold | `Fitch.odd_exact` proves both directions for actual tip-labeled trees. |
| Every feasible prescribed root set containing the focal state | `Fitch.odd_exact_set` proves the full formula, including attainability. |
| Eventual doubling and even initial values | Analytical proofs in the paper. |
| Arbitrary-shape tip optimization and observed-site sensitivity | Proofs in the paper and independent exact comparisons in `check.py`. |

The repository's [Fitch accuracy and safety-radii project](../herbst2019.2-fitch-ancestral-reconstruction) studies stochastic ancestral accuracy and changes on edges. This project studies extremal tip support and tip-edit costs.
