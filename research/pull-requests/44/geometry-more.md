# Geometry research: a third independent batch

This batch continues with three other theoretical questions from the geometry
hub of `questions.tsv`. The catalogue and question directories now live at the
repository root; they are the current counterparts of the task's older
`random-notes/` paths. Each package follows the Fischer reference layout.

## Selection and results

| Priority | Question | Why this target | Result and remaining boundary |
| --- | --- | --- | --- |
| 1 | `owen2011-fast.1` (2011), direct BHV centroid computation | A longstanding algorithmic question with practical importance. Later mean algorithms must be credited; the opportunity is a different exact formulation and a useful structural parameter. | [Orthant SOCP centroids](owen2011-fast.1-orthant-socp-centroids/) gives a polynomial-size second-order-cone formulation on each fixed orthant and a reduction to at most `2^k` such problems, where `k` is a vertex-cover size of the input-split incompatibility graph. The new conic upper bound is proved using an actual timed orthant path, including zero candidate edges. The exact converse uses the published geodesic-support theorem as explicit background. General unparameterized polynomial-time exact mean computation is not settled. |
| 2 | `lin2017.1` (2017), closed geodesic hulls; also `lin2017.2–3` | A complete characterization for a broad arbitrary-dimensional class is preferable to a collection of low-dimensional examples. | [Open-book hulls](lin2017.1-open-book-hulls/) gives the exact hull of any finite sample in `R^d × T_k`, using only the original points and their cross-page spine crossings. It proves compactness, a quadratic-size generator description, LP membership, and finite geodesic iteration bounds. General BHV and orthant complexes with several branching factors remain open. |
| 3 | `lin2018.2` (2018), ordinary vertices of tropical median polytopes | Implicit and tropical-vertex construction has later solutions; ordinary vertices require a separate output-complexity analysis. | [Two-site vertices](lin2018.2-two-site-vertices/) gives the complete ordinary-vertex classification for the symmetric two-site Fermat–Weber set, including degeneracies. For `k` strict interior coordinate differences, the sharp maximum is `k·2^k+2`, with an exact equality criterion. Explicit opposite binary caterpillars attain it with `k = binomial(n,2)−2`. The package includes an exact enumeration implementation; arbitrary larger samples are not generally classified. |

Three agents developed the questions in parallel. The coordinating agent
reviewed the mathematical models, proofs and source fidelity, and implemented
independent numerical and rational checks of the centroid formulation. A
separate agent also reviewed the centroid path, support and coverage arguments.

## Existing results and source corrections

- [PR 33](https://github.com/vltanh/phylogenetics-open-questions/pull/33)
  contains the preceding Tuffley upper-constraint, BHV-bound, and Stiefel
  containment batch. The new centroid package develops the timed-path/conic
  direction recorded there, under a different original question, and is
  self-contained. It does not import an unmerged proof package.
- Existing geometry work in PRs 6, 10 and 18 was checked before selecting these
  targets. The new directories do not replace or duplicate their packages.
- The centroid manuscript credits [Owen–Provan](https://doi.org/10.1109/TCBB.2010.3),
  [Miller–Owen–Provan](https://doi.org/10.1016/j.aam.2015.04.002), and subsequent
  optimization work. The fact that no new splits are needed for a mean is
  existing work, not a new theorem of this batch. The contribution is the conic
  formulation, its explicit path certificate, and the vertex-cover reduction.
- [Takazawa–Sei, Section 4.1](https://doi.org/10.1007/s11222-024-10400-0)
  already uses pairwise spine crossings for a tripod-times-line upper-envelope
  calculation. The open-book package credits this method and extends the full
  compact hull description to arbitrary spine dimension and page count.
  [Lubiw–Maftuleac–Owen](https://doi.org/10.1016/j.comgeo.2020.101626) already gives
  LP-based hull algorithms for single-vertex two-dimensional CAT(0) complexes.
- [Tropical Fermat–Weber Polytropes](https://doi.org/10.1007/s00454-026-00864-4)
  already gives strongly polynomial facet and tropical-vertex construction.
  [Tropical medians by transportation](https://doi.org/10.1007/s10107-023-01996-8)
  includes an exponential cube example for the asymmetric metric. The present
  result concerns ordinary vertices for the symmetric metric, with a sharp
  two-site classification and fully resolved tree inputs. No first-ever
  exponential-polytrope claim is made.
- `yoshida2019.5` is corrected as a **prior-work solution**, not assigned a new
  research directory: [Corel, Theorem 2 and Section 5](https://doi.org/10.1007/s10801-012-0387-8)
  gives projection through an optimal valuated-matroid basis without enumerating
  all fixed-size subsets. [Miura–Yoshida, Remark 7](https://doi.org/10.1007/s41884-023-00098-w)
  explicitly identifies that faster algorithm. Input-representation and basis
  evaluation costs must still be distinguished from the projection formula.

## Validation and handoff

All Lean projects are pinned and **uncompiled**. Complete proof scripts in the
libraries and Solutions have been inspected as source, with no proof holes or
added axioms; deliberately admitted targets occur only in independent Challenge
files. This is not a report of successful Lean elaboration, kernel checking,
axiom-audit execution, Comparator execution, NanoDa execution, or Palomar
acceptance. Standard geometric identifications and published support theorems
are explicitly separated from the new formal targets in the manuscripts.

Each directory includes a draft paper in TeX and PDF, a README with exact scope,
the Lean development, independent Challenge/Solution definitions, comparator
configuration, formalization metadata, audit instructions, and reproducible
computational checks. The source definitions and target statements are checked
for agreement. PDFs are built and visually inspected, and metadata is checked
against the formalization schema.

The centroid checks cover all 1,100 graphs through five vertices, 60 independent
proper-support distance comparisons, 12 analytic product-of-tripod means, and
eight independent global mean comparisons. Rational repairs give replayable
**feasible upper bounds**, not certified optimizer gaps. A numerical solver
warning is retained in the recorded results. The other packages record exact
rational identities, independent vertex enumeration, and hull membership
certificates. These checks supplement the arbitrary-size proofs.

## Work left open

1. Compile each pinned project and run its axiom audit and independent Palomar
   comparator. Any elaboration issue must be repaired without weakening the
   declared statements. No Palomar submission has been made.
2. For centroids, seek a global method avoiding exponential dependence on the
   incompatibility cover, and add certified conic lower bounds or optimization
   gaps to the numerical prototype. Its current exact replay certifies upper
   bounds only.
3. For hulls, extend the crossing-closure argument beyond one common spine.
   Products of independent branching factors lack the same one-crossing
   identity. The conservative iteration bounds can also be sharpened.
4. For tropical medians, classify ordinary vertices for general larger samples
   and study output-sensitive algorithms there. The two-site classification
   supplies a sharp obstruction to an input-polynomial explicit vertex list.

Unsuccessful extensions are retained as explicit boundaries, not theorem
claims. No outside authors have been contacted and no result is marked
kernel-verified.
