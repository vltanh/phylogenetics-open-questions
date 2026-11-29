# Exact STAR averaging for unequal sampling across species

**Question:** `allman2013.2`, posed by Allman, Degnan and Rhodes (2013): how should
a locus with anomalously many individuals from one species contribute to STAR?

**Result:** an exact algorithm averages ordinary STAR over every choice of one
individual per species, without enumerating those choices. It takes **O(M n²)
arithmetic operations per locus**, where M is the number of individuals and n the
number of represented species. All species must be represented in every locus.

This is **partial progress** on the original question. It removes dependence of
the expected distance contribution on sampling multiplicity under the usual MSC
model. It does not establish optimal finite-sample topology risk, correctness with
gene tree estimation error, or a universal choice of quality weights.

## Main results

Let `p_s(C)` be the probability that the selected individual of species s lies
in child leaf set C. With uniform choices, it is the descendant count divided by
that species' sample count. The expected depth of the selected pair's MRCA after
pruning is the sum over binary vertices with children L,R of

```
p_i(L) p_j(L) [1 − ∏_{s≠i,j}(1 − p_s(R))]
+ p_i(R) p_j(R) [1 − ∏_{s≠i,j}(1 − p_s(L))].
```

The corrected off-diagonal distance is twice n minus twice that depth. The
formula counts only ancestors that remain branching after pruning; unary
vertices and a unary root are suppressed. It also permits independent nonuniform
individual choices. The implementation handles zero product factors explicitly.

- **Sampling-invariant target:** the expected matrix is ordinary one-individual
  STAR for every fixed sampling scheme, including locus-specific schemes that
  never repeat. This uses published MSC sampling consistency and STAR fitting.
- **Every linear contrast improves over random downsampling:** exact conditional
  averaging reduces mean squared error and covariance in Loewner order. This is
  a comparison with random one-individual subsampling, not a claim of uniformly
  lower topology error than every STAR variant.
- **A scalar cannot reproduce the correction:** on
  `(((A1,B),A2),(C,D))`, raw pair-averaged STAR gives `(AB,CD,AC)=(7,8,10)`;
  the corrected values are `(6,6,8)`. No scalar weight and common offset, even
  chosen for this tree, transform one into the other.
- **Locus weights:** any deterministic nonnegative weights summing to one retain
  the common expected target. With independent loci, the usual Hoeffding bound
  depends on `1 / sum(weights²)`, not on the number of distinct sampling schemes.

The original STAR and subsequent USTAR papers already prove consistency of
other multi-individual averaging methods. Their methods metrize the full tree
before averaging. Here every pruned tree is remetrized before averaging. The
conditional-variance principle is classical; the contribution is its exact
polynomial evaluation in this phylogenetic problem and the accompanying
sampling and scalar-correction results.

## Files and usage

- [Manuscript source](docs/paper.tex); [PDF](docs/paper.pdf).
- [Practical algorithm](transversal_star.py), Python standard library only.
- [Independent checks](checks/verify.py) and [recorded results](checks/results.json).
- [Lean project](lean/), pinned to Lean/Mathlib `v4.37.0-rc1`.
- [Palomar files](lean/palomar/TransversalSTAR/): independent Challenge, matching
  Solution, Comparator configuration, and v0.4 metadata.

```sh
python3 transversal_star.py examples/genes.nwk examples/species.json --tree
python3 checks/verify.py
python3 lean/scripts/check_package.py
```

The CLI takes one rooted binary Newick gene tree per line and a JSON map from
individual labels to species. It outputs exact rational distances; `--float`
selects floating point. `--tree` writes a rooted UPGMA topology to stderr.
Optional `--weights` accepts a JSON list of deterministic locus weights. The
library API additionally accepts nonnegative individual weights, fixed
independently of the observed genealogy. Branch lengths and internal Newick
labels are ignored.

For later formal checking (not performed for this draft):

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/TransversalSTAR/comparator.json
```

## Proof correspondence and limits

| Paper | Lean declaration | Status in this package |
| --- | --- | --- |
| Lemma 1, literal pruning | `depth_after_literal_pruning` | Draft structural proof, including deletion and unary suppression |
| Lemma 1, ancestor sum | `prunedDepth_eq_eventDepth` | Draft induction on actual labelled binary trees |
| Theorem 2, occupancy formula | `projection_formula`, `star_formula`, `star_literal_average` | Draft finite-product expectation proof |
| Theorem 2, uniform counts | `uniformChoice_normalized`, `uniformChoice_region` | Draft cardinality calculation |
| Theorem 3, common induced law | `pushforward_expectation`, `mean_from_common_restriction_law`, `weighted_common_mean` | Draft finite probability identity; does not assume desired moment equality |
| Lemma 4, triple margin | `triple_margin` | Draft elementary inequality |
| Theorem 5, risk | `risk_decomposition`, `contrast_domination` | Draft exact sum-of-squares identity for every linear contrast |
| Theorem 6, scalar obstruction | `witness_values`, `scalar_reweighting_impossible` | Draft computation on the actual five-individual tree |

**No Lean compilation, kernel verification, axiom audit, or Comparator run was
performed.** The user requested draft Lean proofs without compilation. The source
has undergone manual proof review and static checks; it is not called a compiled
or kernel-verified formalization. Proof libraries and Solutions contain no
`sorry`, `admit`, or custom axioms. Only the Challenge's eight intentional
statement placeholders use `sorry`.

The Challenge imports the theorem-free canonical definitions. It does not import
the proof library. The paper numbers exactly the statements represented by the
draft Lean development. Its MSC application credits the external restriction
property and published STAR theorem; it does not claim a Lean CTMC construction.
The operation count, optimized Python refinement, floating-point behavior,
UPGMA code, and external Hoeffding inequality are outside formal scope. The
covariance assertion is formalized through all linear contrasts.

Independent exact checks passed: **2,118** gene trees through six individuals,
**210** nonuniform-weighted trees (including zero weights), **1,089** zero-factor
vectors, the scalar obstruction, and **40** exact contrast-risk decompositions.
Every tested contrast had strict improvement for that test distribution. These
are mathematical implementation checks, not biological benchmarking.

## Remaining work and provenance

Missing species, genealogy-dependent quality weights, gene tree error, and
finite-sample topology comparisons remain open here. The package is prepared for
Palomar review but has not been submitted or accepted; compilation and Comparator
checks remain outstanding before any verified submission claim.

The-Anh Vu-Le directed the work. OpenAI Codex developed the mathematics,
implementation, draft Lean proofs, manuscript, and packaging. No original author
endorsement or independent human review is claimed. Apache-2.0.

Primary sources:
[Allman–Degnan–Rhodes 2013](https://doi.org/10.1089/cmb.2012.0101),
[Allman–Degnan–Rhodes 2018](https://doi.org/10.1109/TCBB.2016.2604812),
[Blackwell 1947](https://doi.org/10.1214/aoms/1177730497), and
[Hoeffding 1963](https://doi.org/10.1080/01621459.1963.10500830).

## Submission bundle

[submission.zip](submission.zip) contains the manuscript, Lean project, Palomar
files, checks, and license. [SUBMISSION.md](SUBMISSION.md) gives the project
path, entry points, and pending formal validation commands.
[MANIFEST.json](MANIFEST.json) records the bundled source hashes.
