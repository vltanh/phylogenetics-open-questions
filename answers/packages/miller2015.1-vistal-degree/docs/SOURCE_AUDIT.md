# Primary-source and novelty audit

Audit date: 29 November 2026 (America/Chicago; 30 November UTC).

## Original target

The repository row `miller2015.1` asks whether hypersurfaces bounding vistal cells in global NPC cubical complexes can have irreducible components of arbitrarily high degree. Its source is Example 3.2 of Ezra Miller, Megan Owen and J. Scott Provan, *Polyhedral computational geometry for averaging metric phylogenetic trees*, Advances in Applied Mathematics 68 (2015), 51–91, DOI <https://doi.org/10.1016/j.aam.2015.04.002>.

The primary author manuscript <https://arxiv.org/pdf/1211.7046> was inspected at Example 3.2, PDF pp.14–15. It constructs a quadratic cone and then a degree-four boundary by attaching a higher-dimensional cube along a face. The source explicitly distinguishes general cube complexes from BHV orthant complexes, where the squaring coordinate map yields polyhedral vistal cells. Our result concerns the former, exactly as the question requests.

The fresh repository inventory had 251 PRs and no attempt on `miller2015.1`; the corresponding exclusion and untouched-question snapshots were inspected before the new directory was created. Existing attempts on other Miller questions were excluded. No root catalogue was changed by this package.

## Closely related work

1. **Ardila–Owen–Sullivant (2012), Geodesics in CAT(0) cubical complexes.** Primary author PDF: <https://fardila.com/Articles/cat0.pdf>. Section 8 defines geodesic degree through breakpoint coordinates. Proposition 8.5 gives a degree-eight example with symmetric Galois group. This is credited prior algebraic-complexity work; it does not establish the degree of an irreducible component of a fixed-source transition hypersurface. Our lower bound is in a different object, explicitly posed later by Miller–Owen–Provan.

2. **Hayashi (2018), A polynomial time algorithm to compute geodesics in CAT(0) cubical complexes.** Official proceedings: <https://doi.org/10.4230/LIPIcs.ICALP.2018.78>. It supplies an approximation algorithm based on updating breakpoints. A high exact algebraic degree is compatible with efficient approximation. No algorithmic-hardness claim follows from this package's degree lower bound.

3. **Bridson–Haefliger (1999), Metric Spaces of Non-Positive Curvature, II.11.1.** Primary book excerpt: <https://webhomes.maths.ed.ac.uk/~v1ranick/papers/bridsonhaefligerx.pdf>. The convex gluing theorem is the explicit background used to certify the constructed finite unit-cube chain as CAT(0). The construction checks closed complete convex face attachments rather than assuming a CAT(0) outcome.

4. **Classical algebra and analysis.** The tower law, trace transitivity, integrally closed polynomial rings, Gauss's lemma and the holomorphic identity theorem are background. The specific trace-zero recovery lemma, fresh-variable radical chain, and its connection to the cubical graph are proved in the package. The paper explains directly why the open real graph patch has the computed irreducible Zariski closure.

Searches combined `vistal`, `hypersurface`, `degree`, `CAT(0) cubical complex`, and the original article title. They found the above relevant primary sources and no later resolution of this fixed-source component-degree conjecture. This is a documented search result, not an assertion that every unpublished or inaccessible result has been excluded.

## Question screened and skipped

`miller2015.2` was screened first. Its exact original algorithm stops after at least K iterations when the last N iterates have pairwise distance at most epsilon. Brunel–Serres (2024), *Concentration of empirical barycenters in metric spaces*, official proceedings <https://proceedings.mlr.press/v237/brunel24a.html>, Section 3.3, Corollary 13, already gives an explicit PAC iteration horizon for the same finite-point inductive-mean algorithm. Pischke's 2026 preprint, author PDF <https://nicholaspischke.github.io/papers/slln_random_vector_fields.pdf>, Theorems 3.2–3.4, gives uniform-in-time concentration for inductive means, hence bounds applicable to stopping after a minimum horizon. A routine specialization would not meet the user's novelty priority, so that question was skipped without creating a new solution directory.

## Claim boundaries

- Claimed full affirmative resolution of the existential question `miller2015.1`.
- Exact height degree, exponential total-degree lower bound; no unproved exact total-degree assertion.
- General finite CAT(0) cube complexes; no claim that BHV squared-coordinate polyhedrality fails.
- No hardness conclusion, no nonsolvable-Galois conclusion, and no fixed-dimension degree-growth conclusion.
- All 71 Lean certificates compiled on the pinned stack and passed the axiom audit.
