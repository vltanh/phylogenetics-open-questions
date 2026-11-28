# What can a fixed landmark panel determine about a new taxon?

**Q247.** In a fixed $d$-dimensional hyperbolic embedding, $d+1$ landmarks suffice for exact placement of every query precisely when their ambient hyperboloid vectors span $d+1$ dimensions. With noisy distances the paper gives a computable error radius. A panel close to a proper geodesic subspace can have poor accuracy even when the point is identifiable. [Draft paper](paper.pdf) · [LaTeX source](paper.tex) · [Macaulay, Darling and Fourment’s original proposal](https://doi.org/10.1371/journal.pcbi.1011084)

On an additive reference tree, an attachment with unknown pendant length determines a different pair of quantities: its projection onto the subtree spanned by the landmarks, and the total query distance to that projection. The paper proves that these are exactly identifiable, gives a pair-of-landmarks formula to recover them, and bounds their errors under perturbations. Unrestricted attachment and pendant length are identifiable everywhere exactly when the panel spans the whole tree.

## Run

The reference functions accept spatial coordinates of the upper hyperboloid with curvature −1. Precompute a panel once, then supply its distances to the query in the same order. With dimension and panel size fixed, the arithmetic for an embedding update is constant in the number of reference taxa.

```python
from placement import LandmarkPanel
panel = LandmarkPanel([[0, 0], [1, 0], [0, 1]])
spatial_coordinates = panel.estimate([0.5, 0.8, 1.1])
radius = panel.error_radius([0.5, 0.8, 1.1], [0.02, 0.02, 0.03])
```

The radius is conditional on the model distances being within the supplied tolerances. The tree function `hull_coordinates(anchor_distances, query_distances)` returns two anchor indices, the gate's distance along their path, and the effective height. [Implementation](placement.py)

## Verify

Run these commands with Python 3 and NumPy (tested with 2.4.4) and the pinned Lean toolchain.

```sh
python3 verify.py
lake exe cache get Mathlib.Tactic Mathlib.Analysis.SpecialFunctions.Arsinh
lake build
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

Lean verifies the left-inverse recovery, perturbation identity, nonlinear distance bound, rank-deficiency witness for a perpendicular direction, and the tree-profile isometry from extremal anchors. The rank and tree-geometric characterizations and the exact box bound are proved in the manuscript. The synthetic checker covers 240 exact embeddings, 480 noise bounds and 19,656 weighted-tree profile pairs. [Lean proofs](LandmarkPlacement.lean) · [Checker](verify.py)
