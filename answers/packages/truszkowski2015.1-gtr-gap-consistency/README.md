# Joint GTR consistency from gapped alignments

**Partial.** Question
[`truszkowski2015.1`](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv), posed by Truszkowski and Goldman
(2016), asks for consistency when a general time-reversible substitution
model is estimated jointly with the tree.

The maximum pair-law distance identifies composition, the normalized common generator and the reduced unrooted tree. Minimum pair coverage controls consistency in probability. For nested observations the order of coverage matters for almost-sure convergence.

## Result

Condition on the true indel genealogy. Let `k_S` count columns observed on
exactly taxon set `S`, let `K` be a lower bound on every taxon pair's observed
column count, and write

`D = sum over observed S of (q^|S| − 1)`.

For any positive-model candidate whose total log-likelihood is at least the
true model's score minus `η ≥ 0`,

`P(max_pair ||P_pair(candidate) − P_pair(true)||₁ > ε | genealogy)`
`≤ min(1, (16D + 8η)/(K ε²))`.

The theorem holds simultaneously for every pair, without multiplying the
bound by the number of pairs. It permits different gap categories to have
arbitrarily unbalanced sizes. Therefore `K → ∞` and `η/K → 0` suffice for
consistency in probability for every fixed finite taxon set.

The proof controls every category's possible likelihood gain through one
saturated-likelihood regret. The category bound is derived from literal iid
sample arrays and exact multinomial variance, rather than assumed as a
statistical black box. Different categories need not be independent.

An elementary orthogonal-basis argument proves that one stationary GTR pair
law at positive distance identifies the composition, normalized generator,
and that distance. It allows repeated eigenvalues and unrelated eigenbases.
Classical additive-tree uniqueness then identifies the reduced unrooted tree
from all pair distances.

## Assumptions and limits

- The alignment is the true homology alignment, with finite observed columns.
- Root and inserted letters are iid from a common stationary composition.
  Substitutions across sites are independent and independent of the indel genealogy.
- A common unknown irreducible reversible generator applies across edges and
  sites, normalized to mean substitution rate one.
- Candidate pattern probabilities are positive. Approximate maximizers of
  the open positive-model likelihood are covered, including unattained suprema.
- Long indels are allowed only when these model assumptions hold. Duplication,
  substitution-dependent survival, estimated alignment error, rate mixtures,
  and nonstationary ancestral composition are not covered.

The bound is exponential in taxon count in the worst case. It supplies a
consistency theorem, not a practical global likelihood optimizer or an
optimal sequence-length guarantee. Reversible root placement is not identified.

## Almost-sure behavior

For nested true alignments, suppose each mask supplies an iid stream conditional on the schedule. If `K / log log m` tends to infinity, the same optimization tolerance gives almost-sure consistency. The proof controls the saturated likelihood gain uniformly over prefixes by a dyadic maximal bound.

Divergence of all pair and category counts alone need not suffice. On the quartet `12|34`, observations of pair `12` can be rare enough that the competing split `13|24` fits recurring fluctuations in the other pairs. A log determinant contrast excludes every fit of the true split on those occasions, even when the composition and generator are free. The example has minimum coverage of order `log log m` and uses deletion clocks that depend on the branch and the ancestral site index. See [the manuscript](docs/paper.pdf) for the construction.

## Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. Lean covers the finite categorical likelihood bound, the numerical probability limit, spectral uniqueness, quartet perturbation, contrast separation, the score comparison and the finite change of measure. The determinant argument, mask process and almost-sure results are manuscript proofs.

The [scope table](COVERAGE.md) links the results to Lean declarations. The [replay instructions](PALOMAR.md) cover the independent Challenge and library-backed Solution. The [source archive](submission.zip) has a [manifest](MANIFEST.json) and [checksum](submission.sha256).

Run `python checks/verify.py` with NumPy and SciPy. The checker uses exact probability and variance calculations, numerical matrix inversion, and rational quartet pattern counts. The finite score test uses the determinant product contrast. On probability matrices every determinant and cofactor has absolute value at most one, by bounding the permutation sum by the product of the row sums. Thus some fast table must move by at least a quarter of the contrast in L1 distance to fit the true split. Exact fast counts and constant slow patterns give the strict score gap in `separated_score`.

## Sources

Truszkowski and Goldman pose the joint estimation question. Chang treats general Markov models without alignment gaps. See [the literature notes](RESEARCH.md) and [paper source](docs/paper.tex).
