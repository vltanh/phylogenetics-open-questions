# Reconstructing rooted binary tree shapes from leaf samples

How large must a leaf sample be for the complete collection of sampled branching patterns to determine the original tree? Catalogue question clifton2025.1 considers unlabelled rooted binary trees with unordered branches. An ordinary deck records which shapes occur on exactly $k$ leaves. A multideck also records how many of the $k$-subsets give each shape. [Research paper (PDF)](paper.pdf) · [TeX source](paper.tex) · [Clifton et al., Problem 5.1](https://doi.org/10.1016/j.ejc.2024.104076).

For every $n\ge4$, the least sufficient ordinary card size $R(n)$ and the corresponding multideck size $R_{\mathrm m}(n)$ satisfy

$$
 R(n)\ge\left\lfloor\frac{2n+5}{3}\right\rfloor,
 \qquad \frac54\sqrt{2n}-1 < R_{\mathrm m}(n)
 \le\left\lfloor\frac{2n+4}{3}\right\rfloor.
$$

The ordinary lower bound is exact within the class of trees formed by attaching leaves and cherries to a spine. The multideck bounds apply to every tree shape. For $n=4^{j+1}$ the lower bound improves to $(5/2)\sqrt n-1$. At every $n\equiv2\pmod3$, multiplicities strictly reduce the minimum card size needed to recover every host. The two unrestricted functions remain undetermined for general $n$. The published uniform ordinary upper bound $R(n)\le n-1$ for $n\ge6$ still applies.

A second result covers ordinary reconstruction in the presence of arbitrary competitors. If the root daughters have $a\le b$ leaves and the cards omit $d$ leaves, the deck determines the host whenever $a\ge d+2$ and either $a=b$ or $b>a+d$.

### Exact small orders

| Leaves | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Ordinary | 4 | 5 | 5 | 6 | 7 | 8 | 8 | 10 | 10 | 10 | 11 | 12 | 12 |
| Multideck | 4 | 4 | 4 | 4 | 5 | 6 | 6 | 6 | 6 | 6 | 7 | 7 | 9 |

All 26 entries have a kernel-checked upper certificate and a pair of nonisomorphic hosts that agree at every smaller order. Each upper certificate classifies the entire canonical enumeration, including 10,905 shapes at order 16. Clifton et al. had already identified both entries at orders four and five. Their ordinary lower and upper bounds also meet at order six.

### Paper and Lean correspondence

All declarations below lie in the namespace `TreeReconstruction`, except the imported `UniversalHeight.Emb` and `UniversalHeight.shapes_complete`. The first argument of `number` selects the observation, with `false` for sets and `true` for multidecks.

| Statement in the paper | Lean declaration and scope |
|---|---|
| Definition of the observation and reconstruction number | [Reconstruction.lean](Reconstruction.lean) defines `multiplicity`, `SameSet`, `SameMulti`, `DeterminesSet` and `DeterminesMulti`. `positive_iff` identifies positive multiplicity with leaf-induced display. [LeafSelections.lean](LeafSelections.lean) proves that each Boolean selection of original leaf positions occurs exactly once (`masks_complete` and `masks_nodup`), that the restricted tree has one leaf per selected mark (`restriction_size`), that counting its restricted shapes gives the same multiplicities (`multiplicity_on_original_leaves`), and that code equality is rooted unordered isomorphism (`iso_iff_code`). [Numbers.lean](Numbers.lean) defines `number` as the least positive determining size at most $n$, proves minimality and verifies the two observation flags. |
| Theorem 1, for every integer $n\ge4$ | [Numbers.lean](Numbers.lean), `reconstruction_numbers`, proves all three displayed inequalities for the actual minima, including the strict real square-root inequality. `number_step_bound` gives $5\,2^j-1\le R_{\mathrm m}(n)$ whenever $4^{j+1}\le n$. `number_four_powers` specializes to the real bound on powers of four. `number_strict` proves the strict separation of the two minima for $n\equiv2\pmod3$. |
| Theorem 2, exact ordinary reconstruction on leaf/cherry spines | [Ordinary.lean](Ordinary.lean), `Spine.represented` and `Spine.display_iff`, identify every nonleaf card and prove the weighted subsequence test. [OrdinaryBounds.lean](OrdinaryBounds.lean), `Spine.lower_spines` and `Spine.set_lower`, prove failure below the threshold on the class and on unrestricted hosts. [SpineReconstruction.lean](SpineReconstruction.lean), `Spine.separating_word` and `Spine.upper_spines`, give the matching upper bound when both candidates are spines. [Sampling.lean](Sampling.lean), `intermediate` and `set_down`, justify exact-size sampling. |
| Proposition 3, ordinary root-split criterion | [OrdinaryRoot.lean](OrdinaryRoot.lean), `ordinary_root_reconstruct`, compares a host with $a\ge d+2$ and the stated size gap or tie to **any** competitor with $a+b$ leaves and the same $(a+b-d)$-deck. |
| Lemma 4, four-block construction | [Multideck.lean](Multideck.lean), `profile_interchange`, `lift_vanish` and `next_coefficient`, give the exact series identity, agreement below $2k+1$, and the nonzero coefficient on the specified $2k+1$-leaf tree. [MultideckBounds.lean](MultideckBounds.lean), `family_size`, `witness_size`, `family_threshold` and `multideck_lower`, construct the power-of-four family and padded collisions. |
| Four initial pairs and uniform square-root constant | [SeedBounds.lean](SeedBounds.lean), `seed4`, `seed8`, `seed9`, `seed14`, verify the first separating size of each explicit pair. `seed_coefficients` checks all six displayed counts for the three additional pairs. `Collision.bound` iterates and pads any verified pair. `multideck_square_improved` proves $25n<8(k+1)^2$ for every determining multideck size at each $n\ge4$. |
| Lemma 5, identifying a common root daughter | [Buckets.lean](Buckets.lean), `layer_length` and `layer_exchange`, count sampled subsets and allow statistics of unordered shapes. [RootHistogram.lean](RootHistogram.lean), `hist_node` and `hist_bound`, prove the daughter histogram formula and bound. [RootIntervals.lean](RootIntervals.lean) proves strict binomial interval separation and majority. [RootMatching.lean](RootMatching.lean) and [MultideckUpper.lean](MultideckUpper.lean), `root_common`, prove that any equal multidecks under the budget condition force a common daughter. |
| Completing multideck reconstruction | [MultideckSampling.lean](MultideckSampling.lean), `SamplingCounts.cut_equation` and `multi_down`, prove one-deletion double-counting and transfer from size $k$ to every positive $i\le k$ in $n$-leaf hosts. [MultideckUpper.lean](MultideckUpper.lean), `cancel_daughter`, `multideck_upper` and `multideck_two_thirds`, implement cancellation, strong induction, and the explicit floor. |
| Both finite reconstruction numbers | [ExactTable.lean](ExactTable.lean), `exact_thresholds`, proves the two equalities of least sizes for each displayed row. [Finite.lean](Finite.lean) proves that the counting and display routines compute the defined observations and that classifiers and collision witnesses imply upper and lower bounds. [FiniteSlices.lean](FiniteSlices.lean) combines certificates covering consecutive parts of the same enumeration. [FiniteData.lean](FiniteData.lean) contains the test shapes and decision trees. The Order files certify their numerical evaluations by ordinary kernel reduction. |

The bounds concern identifiability from complete collections of subsamples on a known number of original leaves, with unary vertices suppressed.

### Reproduce the checks

From this directory, with Lean 4.35.0 available through Elan and NumPy installed for Python, run

```sh
lake exe cache get
lake build
python3 verify.py
```

The package uses the tree and display definitions from the sibling projects [clifton2023.1-universal-tree-height](../clifton2023.1-universal-tree-height/README.md) and [clifton2025.3-leaf-induced-growth](../clifton2025.3-leaf-induced-growth/README.md). The default Lake target includes the complete table and the [axiom audit](Audit.lean). A build restricted to `lake build +Numbers` checks all three general bounds, their power-of-four and residue-class consequences, the spine theorem, and the ordinary root-split criterion without replaying the large finite classifiers.

The [Python verifier](verify.py) generates the unordered shapes and computes profiles by summing the single-branch contributions and both admissible assignments across the root. It also restricts every nonempty literal subset of leaves in every tree through eight leaves and compares all resulting counts. Its classifications compare complete integer vectors. It also checks the binomial total in every sampled layer, the sharp spine threshold at each host order, and the ordinary root-split criterion against all competitors for the computed sample sizes. The command `python3 verify.py --write-certificates 16` regenerates the finite Lean data and the Order files deterministically. The numerical tables, seed inequalities, and classifiers are rechecked in Lean. To rebuild the manuscript, run `pdflatex paper.tex` twice.
