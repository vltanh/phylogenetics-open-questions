# Four taxa identify reversible DNA evolution with gamma rates and invariant sites

For every stationary irreducible four-state GTR generator, one quartet identifies the unrooted topology, normalized generator, base frequencies, five edge lengths, continuous gamma shape and invariant fraction. The proof includes repeated eigenvalues, one or two pair-distance levels, stars, zero invariant fraction, and non-clock trees. Variable and invariant sites share their stationary frequencies. For larger trees, any full quartet plus one fixed same-nucleotide probability per remaining leaf pair suffices. Three leaves can have identical full pattern laws at different parameters.

[Draft paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [GTR proof](paper/reversible.tex)

| Substitution family | Examples | Population guarantee |
| --- | --- | --- |
| Equal input | JC69, F81 | Full recovery. Seven connectivity readings suffice on a known split. A separate invariant composition is also allowed. |
| Transition and transversion models | K80, K81, F84, HKY85, T92, TN93 | Full recovery against any stationary GTR competitor. TN93 and its submodels also have an arbitrary-rate topology test. |
| Other reversible models | TPM, TIM, TVM, SYM, GTR | Full recovery, including positive-branch quartets with only two distance levels. |

An overlapping model name is not a parameter. The theorem identifies the generator. For ordinary constant-rate GTR the matrix logarithm of one population pair transition gives the generator times its distance. Finite-category gamma implementations use a different rate law.

## GTR quartet inference

[infer_reversible.py](infer_reversible.py) fits the exact continuous-rate pattern likelihood on all three splits, with no molecular clock. Supply a four-record A,C,G,T FASTA or a CSV with columns `pattern,count`. Python dependencies are NumPy, SciPy and mpmath. From this directory:

```sh
python infer_reversible.py quartet.fasta --model GTR
python infer_reversible.py counts.csv --model TN93 --starts 4
python check_reversible.py --examples
```

The output lists every split with its likelihood, fitted parameters, convergence flag and active search bounds. Lengths are expected substitutions on a variable site. Exchangeabilities are ordered AC, AG, AT, CG, CT, GT. The reported log-likelihood floor gives a simultaneous finite-sample confidence set of parameters whose log likelihood exceeds that floor. A local optimizer cannot certify that an entire split falls below it.

[Independent checks](check_reversible.py) compare all 256 pattern cells for 24 model specifications against rate quadrature and matrix-exponential pruning. In two seeded GTR alignments of 500 and 1,000 sites both fits recovered the generating split, but estimated zero invariant mass when the generating value was 0.20. These two fits illustrate sampling variability.

## Equal-input inference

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
| [Reversible.lean](Reversible.lean) | Constant-square construction, repeated-mode tensor separation, and recovery of rates and scaled geometry from the exceptional-case projected observations. `F81.spectral_rates` in Quartet.lean checks the second rectangle criterion. |
| [Patterns.lean](Patterns.lean) | Reconstruction of partition weights, split, frequencies and metric parameters from the labeled quartet pattern law. Main theorem `F81.siteLaw_injective`. `F81.contrast_dual` identifies the population split score. |
| [Model.lean](Model.lean) | Gamma density integral, path-union and partition-table checks, exact three-taxon moment collision. |
| [Invariant.lean](Invariant.lean) | Separate invariant composition and arbitrary-size distance-matrix recovery. Main theorems `F81.separateLaw_injective` and `F81.quartet_and_pairs`. |

The paper derives the marginalized model from independent equal-input edge transitions conditional on the shared site rate. It proves tree reconstruction from the recovered distances, identification of an F81 point against stationary GTR competitors with shared class frequencies, and strong consistency of near-maximum-likelihood fits in the equal-input family. The complete GTR argument, including the Markov moment identities, the use of the published pairwise theorem and the assembly of its cases, is in the paper. The table specifies the scope of the Lean proofs.

## Build

Run from this directory with the toolchain in `lean-toolchain` (Lean 4.19.0). The manifest pins mathlib and its dependencies.

```sh
lake exe cache get
lake build
```

To rebuild the PDF, run `pdflatex paper.tex` twice from `paper/` using a standard TeX Live installation.
