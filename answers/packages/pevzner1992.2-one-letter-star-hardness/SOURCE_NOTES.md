# Sources, model, attribution, and limits

## The source problem

The exact catalogue ID is `pevzner1992.2`: optimal ℓ-star/G-configuration selection for `ℓ>3`, proposed as a route to the `2−ℓ/k` approximation guarantee.

- Pavel A. Pevzner, *Multiple Alignment, Communication Cost, and Graph Matching*, SIAM Journal on Applied Mathematics 52(6), 1763–1779 (1992), [DOI](https://doi.org/10.1137/0152101).
- The article's catalogue formulation and publisher abstract were available. The full original SIAM PDF fetch was blocked with HTTP 403; the model was checked against the author's own subsequent textbook rather than claiming a full-PDF read of the 1992 article.
- Pevzner, *Computational Molecular Biology: An Algorithmic Approach*, MIT Press (2000), Chapter 7, especially Sections 7.3–7.5, pp. 126–130. An accessible [textbook PDF](https://research-solution.com/uplode/books/book-24835.pdf) was indexed and readable through source retrieval. The coordinating agent independently checked the definitions too.

The textbook defines an ℓ-star as `t` cliques of order `ℓ` sharing one center, so `k=(ℓ−1)t+1`. It gives communication weight `k−ℓ+1` on center edges and one on within-group edges, and uses these weights in the pairwise alignment objective. The present paper sets `r=ℓ−1`, `N=tr`, and `λ=N−r+1`, and doubles the ordinary unordered-pair score. The doubled convention is used consistently in the manuscript, Lean statements, and independent checker.

## Prior intractability and approximation work

Tao Jiang and Guohui Lin's [course notes](https://www.cs.ucr.edu/~jiang/cs215/compbiol-dragonstar.pdf), Lecture 6, slide 83 (PDF page 84), already state intractability of optimal ℓ-star selection for `ℓ>3`, referring to three-dimensional matching. These are undated notes; this package does not assert a publication date or priority beyond that explicit prior statement.

Vineet Bafna, Eugene L. Lawler and Pavel A. Pevzner, *Approximation algorithms for multiple sequence alignment*, Theoretical Computer Science 182, 233–244 (1997), [DOI](https://doi.org/10.1016/S0304-3975(97)00023-6), provide balanced-family algorithms giving the `2−ℓ/k` guarantee for fixed `ℓ`. Thus general guide hardness is not a newly discovered obstruction to the existence of that approximation guarantee.

The proposed contribution here is the fully explicit restricted reduction: all strings have length exactly one, no empty strings, a supplied metric with three positive values and arbitrarily small relative spread, exact global center forcing, and an exact excess-cost correspondence. No exhaustive novelty certification or claim of being the first general hardness proof is made.

## Hard source problem

David G. Kirkpatrick and Pavol Hell, *On the Complexity of General Graph Factor Problems*, SIAM Journal on Computing 12(3), 601–609 (1983), [DOI](https://doi.org/10.1137/0212040). The primary [UBC technical-report page](https://www.cs.ubc.ca/tr/1981/tr-81-07) states the theorem: an `H`-factor problem is NP-complete if fixed `H` has a component with at least three vertices. In particular, this covers every fixed `K_r` with `r≥3`.

A `K_r`-factor is a partition of the vertices into `r`-cliques. The Lean representation uses a permutation into `t` blocks of `r` positions, so coverage, disjointness and block size are built in. The formal reduction proves exactly the finite existence/value equivalence. The classical NP-completeness theorem is cited in the paper, not assumed as a new Lean axiom.

To ensure `t≥2`, one may pad the graph by two disjoint `K_r` components. Connected cliques cannot span disconnected components, so the factor question is preserved. Input orders not divisible by `r` are immediate no-instances. These standard encoding steps and polynomial-time complexity are paper arguments, not a formalized machine model.

## Scope checks

- All input strings have one character, including the special hub; the gap is an additional symbol, not an empty input row.
- The minimization covers **all** guide centers and all legal one-letter alignments. Root forcing is a theorem with a strict quantitative gap, not a supplied constraint.
- The distance table satisfies the triangle inequality including the gap. `D=2` permits ties between a substitution of cost four and two gap costs; the proof requires one-column optimality, not uniqueness, so ties cause no problem.
- The alphabet and scoring table grow with graph size. The result does not imply hardness for a fixed DNA alphabet or one fixed substitution matrix.
- The hard task is selecting the communication-weighted guide. Ordinary SP alignment is trivial on this family.
- The exact identity is additive over a quadratic baseline. It does not establish multiplicative APX-hardness of total guide cost.

Source reading and independent finite checks were completed on 29 November 2026. Authors were not contacted, and human review remains pending.
