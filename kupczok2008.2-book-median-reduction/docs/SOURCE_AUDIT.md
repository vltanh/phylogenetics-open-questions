# Source and novelty audit

Audit completed 29 November 2026 (client date; UTC work crossed into 30 November).

## Original question and priority

The catalogue row `kupczok2008.2` is theoretical, from 2008, and already marked partial. It asks for a closed formula **or a method avoiding a search over the whole tree space** for a median under the geodesic distance. Its source locator is Section 5, page 589, of Kupczok, von Haeseler and Klaere, *An Exact Algorithm for the Geodesic Distance Between Phylogenetic Trees*, DOI [10.1089/cmb.2008.0068](https://doi.org/10.1089/cmb.2008.0068).

The article's discussion was read in the author's thesis reproduction, Chapter 2, available through the [University of Vienna repository](https://utheses.univie.ac.at/detail/8903/). The paragraph defines minimization of total geodesic distance, says a closed formula is unknown, and discusses selecting an observed tree as a simpler alternative. This package targets the search-avoidance direction with an exact convex reduction, rather than claiming a radical formula.

Priority rationale: the question is longstanding; a multi-page median is a practically useful point estimate; the proof can remove an arbitrary-page search; weights and atoms matter for posterior samples and unresolved trees. The attempted PCA alternatives were not pursued after this target produced a concrete stronger theorem.

## Closest primary predecessors

| Source examined | Established scope | Distinction from this draft |
|---|---|---|
| [Bačák (2014), *Computing Medians and Means in Hadamard Spaces*](https://doi.org/10.1137/140953393), [arXiv:1210.2145](https://arxiv.org/abs/1210.2145) | Convergent general median/mean iterations in Hadamard spaces | General iterative computation is prior. The new target is exact spine certification and reduction to at most one page program. |
| [Benner, Bačák and Bourguignon (2014), *Point estimates in phylogenetic reconstructions*](https://doi.org/10.1093/bioinformatics/btu461), [author manuscript](https://arxiv.org/abs/1305.3692) | Applied BHV posterior mean and median estimation | Numerical median estimation is prior, and is not claimed here. |
| [Botte (2019), *Facility Location in the Phylogenetic Tree Space*](https://d-nb.info/1182033555/34), Theorem 4.4, pp. 51–53 | Two adjacent orthants unfold to a Euclidean problem | The present theorem handles arbitrarily many pages with a shared positive-dimensional face. |
| Same thesis, Definition 4.5, Lemma 4.6, Theorem 4.7, pp. 54–55 | Completely incompatible orthants meet at the origin; a majority page contains every median, otherwise the origin is a median | This is an important predecessor, not a new discovery. The present exact vector test refines the origin-only condition and includes varying common-face coordinates and atoms. |
| Same thesis, Sections 4.3–4.4; [Botte (2021), *Fixed gate point location problems*](https://doi.org/10.1007/s11750-020-00551-4) | Fixed origin gate and related Euclidean location transformations | The shared face here can have positive dimension; cross-page distances couple the common coordinates with radial sums. |
| Same thesis, Lemma 3.2 and Theorem 3.4, pp. 42–47 | Deleting a split absent from an observation decreases its distance; medians have no unused split | Used as published background for global BHV containment. The weighted extension is immediate from the pointwise inequalities. It is not reclassified as a new result. |
| [Hotz et al. (2013), *Sticky central limit theorems on open books*](https://doi.org/10.1214/12-AAP899), [arXiv:1202.4267](https://arxiv.org/abs/1202.4267) | Open-book geometry, folding, and squared-distance means | The geometry is prior; the nonsquared weighted median certificate and conic reduction are the target here. |
| [Comăneci (2024), *Tropical convexity in location problems*](https://doi.org/10.1007/s00186-024-00869-w), Section 7.1 | Points to Botte for BHV Fermat–Weber Pareto/co-Pareto and consensus properties | This citation prompted direct examination of Botte; those general properties are not novelty claims. |

The Botte dissertation was read directly, including a text search for median, open-book, adjacent-orthant, gate, and Fermat–Weber passages. Its open-book mentions concern means and a BPA counterexample. No exact multi-page common-face median certificate of the present form was located. The thesis title page identifies Georg-August-Universität Göttingen; the 2021 article is TOP 29, 547–582. Bibliographic coauthors and page ranges were checked against primary author/publisher records.

Search families included `BHV median open book exact`, `Fermat Weber tree space`, `geometric median open books`, `Botte median common face`, and the original title/DOI. The audit consulted both web search engines and primary full text. No universal novelty claim is made: a literature expert may identify a more distant location-theory analogue.

## Repository avoidance audit

The coordinating agent scanned top-level question directories across every fetched `origin` branch and PRs 1–105, then searched all branch Markdown for `kupczok2008.2`. No earlier directory or Markdown mention was found. Baseline main:

`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

Previously attempted `owen2011-fast.1` orthant SOCP centroids and `nye2017.2` signed-star means were explicitly excluded. This result does use conic optimization, but its new mathematical content is the nonsquared objective, nonsmooth atom balance, and unique improving page theorem; it does not repackage a mean theorem as a new question.

## Claims deliberately not made

- No complete solution of the median problem for arbitrary BHV supports.
- No formula in radicals, generic rational-output guarantee, or finite-bit exact solver guarantee.
- No novel claim for general convergent median iteration, open-book geometry, or unused-split deletion.
- No complete classification of every nonunique median configuration.
- No Lean kernel verification, comparator acceptance, or author endorsement.

The global BHV application requires the explicitly stated split decomposition. The actual new proofs begin with the displayed raw-data metric formula; the published BHV-to-book identification and support theorem remain cited geometric inputs.
