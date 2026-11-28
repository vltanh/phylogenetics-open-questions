# Four taxa identify F81 with gamma rates and invariant sites

A quartet identifies its unrooted split, all five branch lengths, the equilibrium frequencies, the shape of a continuous gamma rate distribution and the fraction of invariant sites. The result includes star quartets, equal branch lengths and a zero invariant fraction. With a separate composition for invariant sites, that composition is identifiable whenever the class has positive mass.

For any larger tree, one full quartet marginal together with one fixed discordant state-pair probability for each taxon pair suffices. Positive finite pendant lengths and at least four states with positive variable-site frequency are assumed. The gamma rate scale is fixed. Two equilateral tripods with identical full pattern laws show that four taxa are necessary for a global guarantee.

[Draft paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

## Finite-alignment inference

The seven-reading map has an invertible Jacobian at every admissible quartet, including stars and zero invariant fraction. The draft proves local analytic inversion, a first-order sampling law on resolved quartets, and a simultaneous confidence-box test. For topology alone, three centered contrasts recover the displayed split under any shared rate distribution with a positive split signal. The known-frequency sample bound for a quartet is `N > 8 B² log(6/δ) / γ²`, where γ is its exact two-pair partition probability and B bounds one site score.

[infer_quartet.py](infer_quartet.py) accepts a four-record aligned DNA FASTA or a CSV with header `pattern,count`. It requires Python 3, NumPy, SciPy and mpmath. The four sequences must contain only A, C, G and T. For example, from this directory:

```sh
python infer_quartet.py quartet.fasta --delta 0.05
python infer_quartet.py quartet.fasta --topology-only
python infer_quartet.py counts.csv --separate
python infer_quartet.py counts.csv --topology-only --frequencies 1/4,1/4,1/4,1/4
python infer_tree.py alignment.fasta --reference TaxonA --delta 0.05
python check_inference.py
```

[infer_tree.py](infer_tree.py) estimates topology on four or more taxa. It uses the `n−1 choose 3` quartets containing a fixed reference taxon. A complete, compatible set of certified calls yields an unrooted Newick tree. With missing calls it returns supported rooted triples relative to the reference. The reference supplies no historical root assumption. The default estimates shared frequencies; known variable-site frequencies may also be supplied.

`split_order` lists the taxa as two successive pairs. `point_estimate` reports `p, alpha, a, b, c, d, e` in that order. The first four lengths are pendant lengths in the returned split order and `e` is internal. The lengths use the gamma-scaled units of the paper. Multiply them by `alpha` for conditional-mean-one equal-input units. The frequency argument, when used, specifies known variable-site frequencies in A,C,G,T order. `topology_certified` and `parameter_certificate` record which claims pass the simultaneous confidence checks. An unresolved call may still have a numerical point fit. The nominal coverage assumes independent columns, the specified model, and correct supplied frequencies.

[check_inference.py](check_inference.py) uses an independent rational edge-cut expansion, all three tree splits, differing invariant-site composition, a star, and a seeded multinomial alignment. In the one-million-site check, the split was certified while the full parameter box was unresolved. The exact-reference box tests use artificial multiplicities for verification.

## Proof and verification

| File | Contents |
| --- | --- |
| [Quartet.lean](Quartet.lean) | Real-variable proof of the two rectangle identities' rigidity and recovery from seven quartet readings. The new `F81.jacobian_kernel` proves the explicit seven-row matrix has trivial kernel. |
| [Patterns.lean](Patterns.lean) | Reconstruction of partition weights, split, frequencies and metric parameters from the labeled quartet pattern law. Main theorem `F81.siteLaw_injective`. `F81.contrast_dual` identifies the population split score. |
| [Model.lean](Model.lean) | Gamma density integral, path-union and partition-table checks, exact three-taxon moment collision. |
| [Invariant.lean](Invariant.lean) | Separate invariant composition and arbitrary-size distance-matrix recovery. Main theorems `F81.separateLaw_injective` and `F81.quartet_and_pairs`. |

The paper derives the marginalized model from independent equal-input edge transitions conditional on the shared site rate. It proves tree reconstruction from the recovered distances, identification of an F81 point against stationary GTR competitors with shared class frequencies, and strong consistency of near-maximum-likelihood fits in the equal-input family. These tree-metric, spectral and asymptotic arguments are in the paper.

## Build

Run from this directory with the toolchain in `lean-toolchain` (Lean 4.19.0). The manifest pins mathlib and its dependencies.

```sh
lake exe cache get
lake build
```

To rebuild the PDF, run `pdflatex paper.tex` twice from `paper/` using a standard TeX Live installation.
