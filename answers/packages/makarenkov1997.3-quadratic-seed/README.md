# Quadratic starting-pair search for Algorithm 4

This draft addresses `makarenkov1997.3`. Start with any Makarenkov–Leclerc Algorithm 4 seed, and close its backward order into a cycle on the nonanchor labels. Score all legal cuts of that cycle in both orientations when the surviving edges satisfy the anchor triangle inequalities. Compare them with the original baseline tree, including clipping when needed. The search takes quadratic time and linear auxiliary space and gives squared error no higher than the baseline.

The five-label example improves a diameter seed from 10,251 to 8,266 squared error. A seed outside the searched cycle attains 3,978 with the same root, so the result is a partial answer. Algorithm 5, all-pair search, and the later fixed-topology refit remain open at this time bound.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source comparison](docs/sources.md) and [credits](docs/CREDITS.md)
- [Quadratic selector](scripts/choose_pair.py) and [independent direct checker](checks/verify.py)
- [Lean draft](lean/QuadraticSeed/Core.lean) and [pinned standalone Palomar archive](palomar-source.zip)

Run `python scripts/choose_pair.py distances.json` with a symmetric square JSON matrix. The selector defaults to a diameter pair. Supply `--anchor I --seed J` to use a different indexed pair. Matrix entries can be integers, decimal numbers, or rational strings such as `"3/2"`. The script returns the selected seed, forward order, exact sum of squared residuals, and a weighted edge list. It uses Python 3.10+ and the standard library.

Run `python checks/verify.py` to reproduce the five-label example and compare the fast selector with direct enumeration and independent fitting. The checker covers 1,779 baselines, 12,276 cut-legality checks, and 5,104 direct fit checks, including 1,148 clipped baselines.

Seven draft Lean proofs remain unfinished. Lean and Comparator were deferred.
