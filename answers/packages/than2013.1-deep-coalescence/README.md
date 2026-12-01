# The spectrum of deep-coalescence diameters

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Main Lean theorem](Spectrum.lean) · [Verified spectrum enumeration](Enumeration.lean)

Than and Rosenberg conjectured in 2013 that, on the same taxa, a gene tree with more cherries cannot have a larger maximum deep-coalescence cost. The first reversal occurs on ten taxa. A three-cherry tree has diameter 33, and a two-cherry tree has diameter 32. Figure 1 gives both trees. A cherry consists of two sibling leaves. The diameter maximizes the extra-lineage reconciliation cost over all rooted binary species trees with the same distinct taxa.

## What determines the diameter?

Let the gene tree have $n$ leaves, and let $k_h$ count internal vertices whose longest path down to a leaf has $h$ edges. Its diameter is exactly the number of unordered pairs of internal vertices with different heights,

$$D=\binom{n-1}{2}-\sum_{h\ge1}\binom{k_h}{2}.$$

For every leaf count and cherry count, the paper characterizes all realizable height profiles and thus every attainable diameter. It identifies the two extremal profiles. The largest possible reversal over all cherry counts is asymptotic to $4/27$ of the full diameter scale. Every maximizing pair has adjacent cherry counts, and the smaller count lies within a bounded distance of $n/3$ as $n$ grows.

The manuscript also derives the limiting spectrum at each cherry density, exact counts of labeled trees by diameter and cherries under the uniform model, and exact finite-sample moments of every fixed order under a Markov branching split law. The large-tree normalized diameter converges to different constants under the uniform (PDA) and Yule–Harding models. The introduction and related-work section discuss the inference setting, the 2013 conjecture and the existing linear-time algorithm of Górecki and Eulenstein.

## Formal verification

| Lean file | Result |
|---|---|
| [Attainment.lean](Attainment.lean) | `HeightProfile.BranchTree.diameter_formula` proves the upper bound for every species tree and constructs a caterpillar that attains it. The tree size and distinct taxon labels are arbitrary. |
| [Spectrum.lean](Spectrum.lean) | `HeightProfile.BranchTree.spectrum` equates the full optimization problem at fixed leaf and cherry counts with the arithmetic characterization of attainable profiles. |
| [Enumeration.lean](Enumeration.lean) | `mem_diameters` proves the executable enumeration correct. `before_ten` rules out all smaller reversals. `twelve_four` certifies the spectrum at twelve leaves and four cherries, including the gap at 44. |
| [Counterexample.lean](Counterexample.lean) | Two explicit labeled gene trees, two maximizing species trees, and independent upper certificates against every valid species tree on their ten taxa. |
| [Coverage.lean](Coverage.lean), [Envelope.lean](Envelope.lean) | Clade coverage, upper bounds over all species-tree splits, and the sum of the layer penalties. |
| [Skeleton.lean](Skeleton.lean), [Profiles.lean](Profiles.lean) | Inverse pruning, feasible profiles, greedy prefix dominance and the discrete convex inequality that maximizes the penalty. |

The extremal uniqueness arguments, finite-gap bound, limiting spectra, worst-reversal asymptotics, counting and random-tree results have manuscript proofs. The Python programs reproduce the numerical claims with integer or rational arithmetic.

## Reproduce

Run these commands from this directory. The Lean project pins Lean 4.19.0 and uses its standard library. The Python scripts require Python 3.10 or newer and use its standard library.

```sh
lake build
python3 verify.py --exact 12 --shapes 17
python3 distribution.py --taxa 12 --cherries 4 --height 10
python3 moments.py --taxa 10 --order 2
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The verifier optimizes over all species-tree splits for every gene shape through twelve leaves. Through seventeen leaves it independently reconstructs the feasible profiles, sharp endpoints and labeled-tree counts by enumerating all unordered shapes and their plane embeddings. Through ten leaves it compares the first three moments to direct sums over tree shapes under each model.
