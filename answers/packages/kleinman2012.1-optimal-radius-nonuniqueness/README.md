# Optimal safety radius does not characterize balanced minimum evolution

**Result status: Claimed.** The six-taxon counterexample is a claimed refutation of Conjecture 3.4.7, including a radius-1/2 criterion with a strict-metric unique winner differing from BME.

This is an unpublished project claim. The pinned Lean build and axiom audits passed; external human review and Palomar submission remain pending. A checked project claim is separate from a verified literature solution.

This directory addresses question `kleinman2012.1`: Conjecture 3.4.7 of
[Kleinman's 2012 thesis](https://escholarship.org/uc/item/6cp9n3nj). The conjecture
asks whether every BME-like linear criterion with optimal infinity-norm safety
radius `1/2` selects the same tree topologies as balanced minimum evolution
(BME).

The [paper](docs/paper.pdf) gives a counterexample on six taxa that is invariant
under every relabelling. It adds the BME score of the full tree to the BME scores
of all six single-taxon deletions:

\[
C(T,D)=L_{\mathrm{BME}}(T,D)+\sum_{x\in X}L_{\mathrm{BME}}(T-x,D-x).
\]

This is exactly Kleinman's criterion `φ_f` with split weight **6 on trivial
splits and 7 on nontrivial splits**. It has exact safety radius `1/2`, yet its
unique global minimizer differs from BME on a strict metric. The result concerns
the generalized class in Section 3.4 of the thesis. Its score on a true tree is
six times the pendant-edge total plus seven times the internal-edge total;
Kleinman's separate uniqueness theorem for criteria normalized to estimate
ordinary total tree length is unaffected.

**Verification status:** the complete pinned Lean build, all eight selected
target axiom audits, and the whole-library audit of **3,306 declarations** passed.
The independent exact arithmetic replay and source audit also passed. Comparator matched all eight target statements and its axiom policy; **Lean and
NanoDa** accepted the identical solution export. See
[the audit](docs/AUDIT.md) for the execution record. The proof library
uses kernel-checked finite decisions and explicit mathematical arguments. No
Palomar submission has been made.

## The strict global counterexample

With taxa labelled 1 through 6, use

\[
D=\begin{pmatrix}
0&3&3&2&3&4\\
3&0&2&4&4&2\\
3&2&0&3&5&3\\
2&4&3&0&4&5\\
3&4&5&4&0&3\\
4&2&3&5&3&0
\end{pmatrix}.
\]

Every triangle inequality on three distinct taxa has slack at least 1. All 105
binary unrooted trees are included in the comparison.

| Criterion | Unique minimizing tree, in Newick notation | Minimum score | Gap to the best other tree |
| --- | --- | ---: | ---: |
| BME | `((1,4),5,((2,3),6))` | `141/16` | `1/16` |
| `C` | `((1,4),5,((2,6),3))` | `437/8` | `3/16` |

The two trees differ by one nearest-neighbor interchange. Both gaps are attained
by competitors, so the displayed values are exact.

## Why the safety proof covers all real inputs

Trees are represented by complete compatible triples of nontrivial split masks.
The certificate checks that this universe contains exactly 105 trees, and that
the coefficient tables agree with definitions computed directly from splits and
taxon deletion. The actual subset formula (3.9) in Kleinman's thesis is checked
separately, establishing membership in the claimed class.

For every ordered pair of distinct trees, let `v` be the competitor's integer
coefficient vector minus the true tree's vector. On each split `s` of the true
tree, the certificate establishes

\[
g_s=v\cdot\delta_s\ge0,\qquad
0<\lVert v\rVert_1\le2\sum_s g_s.
\]

Pendant-split evaluations are zero. If every edge length is at least `m > 0`
and every coordinate error has magnitude at most `ε < m/2`, then the score
difference before its positive normalization is at least

\[
m\sum_s g_s-\varepsilon\lVert v\rVert_1
\ge(m/2-\varepsilon)\lVert v\rVert_1>0.
\]

The finite checks therefore imply the guarantee for arbitrary positive real
edge lengths and arbitrary real perturbations. They are not a sampling argument.
The midpoint of two distinct unit-edge tree metrics proves that no radius larger
than `1/2` is possible. The six-taxon proof does not assume the general BME
safety-radius theorem.

## Broader result and formal scope

The paper also characterizes when a nonnegative mixture of reconstruction
scores preserves strict recovery: its positive-weight observation maps must
separate every pair of candidates. The sufficiency and necessity statements
are proved generically in Lean.

For BME scores on arbitrary taxon subsets, this gives a characterization by
phylogenetic decisiveness. That application explicitly uses the published
[BME safety-radius theorem](https://doi.org/10.1007/s11538-010-9510-y) and the
standard interpretation of restricted trees. Those background results are not
reformalized here. The complete six-taxon counterexample, including its radius,
has its own finite certificate proof and is the main formal target.

An extension giving strict disagreement for every larger taxon count is recorded
in [the research checkpoint](docs/RESEARCH_CHECKPOINT.md). It is not asserted as a
theorem of the paper or a completed Lean result.

## Lean and Palomar targets

The independent [Challenge](lean/palomar/RadiusNonuniqueness/Challenge.lean)
imports Mathlib and copies the genuine
[definitions](lean/RadiusNonuniqueness/Defs.lean). The
[Solution](lean/palomar/RadiusNonuniqueness/Solution.lean) proves the same
statements from the proof library. Only the Challenge contains intentional
`sorry` placeholders.

| Selected declaration | Meaning |
| --- | --- |
| `finite_cone_gap` | Finite split inequalities imply a positive score gap for every admissible real metric perturbation. |
| `certified_has_half_radius` | The generic certificate implies half safety radius for the concrete score definitions. |
| `mixture_exact_half_radius` | The deletion mixture has radius exactly `1/2`. |
| `bme_has_half_radius` | The same finite argument independently establishes the BME guarantee on six taxa. |
| `witness_scores` | The two winning scores are exactly `141/16` and `437/8`. |
| `symmetric_counterexample` | Class membership, consistency, permutation invariance, exact radius, and different unique minimizers on a strict metric. |
| `separating_mixture_unique` | Separating positive-weight observations preserve unique recovery. |
| `nonseparating_identical_scores` | Without separation, two distinct candidates have identical scores for every cost array. |

All 35 original public theorem signatures are preserved. The compatibility
predicate has an explicit Lean proof of equivalence to its original pairwise
form. Balanced coefficient lookups are proved equal to the original tables;
finite checks are split into bounded modules, and relabelling invariance uses
checked swaps followed by permutation induction. These changes preserve the
original score, topology universe, and conclusions. See
[the fidelity receipt](checks/target-fidelity.json).

Auxiliary declarations establish enumeration completeness, literal class
membership, all cone inequalities, exact competitor bounds and their attainment,
the minimum triangle slack, and the sharp boundary construction. The paper's
Section 6 maps its statements to the proof declarations.

## Reproduction

The exact replay uses only Python's standard library:

```sh
python3 checks/verify.py --write-report
python3 checks/source_audit.py
python3 lean/scripts/sync_challenge_defs.py --check
```

The [recorded arithmetic report](checks/verification.json) includes:

| Check | Count or result |
| --- | ---: |
| Complete binary topology universe | 105 |
| Ordered-pair cone certificates for `C` | 10,920 |
| Ordered-pair cone certificates for BME | 10,920 |
| Literal Kleinman coefficient identities | 3,780 |
| Split-consistency comparisons | 3,255 |
| Permutation/tree comparisons | 75,600 |
| Independent graph and leaf-deletion cross-checks | Passed |
| Strict metric, exact global optima and sharp boundary | Passed |

Lean and Mathlib are pinned at `v4.37.0-rc1`. Reproduce the kernel checks with:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/RadiusNonuniqueness/comparator.json
```

The submission bundle is
[`lean/palomar/RadiusNonuniqueness/`](lean/palomar/RadiusNonuniqueness/), including
the Challenge, Solution, Comparator configuration and registry metadata. Its
project path is `kleinman2012.1-optimal-radius-nonuniqueness/lean`.

The PDF can be rebuilt with `pdflatex paper.tex` twice from `docs/`. The refreshed
eight-page PDF was visually checked on every page. The self-contained archive is generated by `python3 checks/package.py`; its payload
hashes are recorded in `submission/MANIFEST.sha256`.

## Priority and credits

The source thesis, later BME robustness and consistency literature, and the
repository's prior branches and PRs were checked before pursuing this question.
No earlier treatment of this particular counterexample was located; independent
bibliographic priority confirmation remains pending. Existing BME theory and
phylogenetic decisiveness are credited in the paper.

The-Anh Vu-Le directed the research. OpenAI Codex developed the argument,
performed the exact computations and independent agent audits, and prepared the
manuscript, Lean draft and submission files. Independent human peer review remains outstanding.

## License

Apache-2.0 ([license](LICENSE)).
