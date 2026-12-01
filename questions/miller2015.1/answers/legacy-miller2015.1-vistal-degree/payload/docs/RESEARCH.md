# Research record — 29 November 2026

## Target

Catalogue `miller2015.1`, Miller–Owen–Provan, *Polyhedral computational geometry for averaging metric phylogenetic trees*, Example 3.2 (published p. 64), DOI <https://doi.org/10.1016/j.aam.2015.04.002>. The authors conjecture that hypersurfaces bounding vistal cells in global NPC cubical complexes can have irreducible components of arbitrarily high degree. Their example reaches degree four by rotating an offset cone when a new cube is attached along a face of codimension two.

Primary author manuscript: <https://arxiv.org/pdf/1211.7046>, pp. 14–15 in the PDF. The existing repository's 251-PR inventory through 30 November 2026 has no attempt on this ID. No directory on this question was found in the refreshed exclusion list.

## Candidate full resolution

For each k≥0, glue a chain of k+1 unit cubes C_0,…,C_k of dimensions 3,…,k+3 to a two-cube source block. The result has k+3 maximal cubes and dimension k+3. Each attachment is along an entire convex face, so the usual CAT(0) convex gluing theorem applies.

Use coordinates (z,y_0,…,y_{k-1},x_k,y_k) on the terminal cube. Its distance in the transverse corridor to the initial vertex is the nested radius

    R_k = sqrt(x_k²+y_k²),
    R_i = sqrt((1+R_{i+1})²+y_i²), i=k−1,…,0.

The source block is [-1,0]×[-1,1]×[0,1], divided at z=0. Glue C_0 along the edge {(0,z,0):0≤z≤1}. Put the fixed source at (-3/10,-c,2/5), with c=1/(8(k+2)). Its perpendicular distance to this edge is b=1/2. The geodesic crosses the edge in its interior exactly when bz>cR_0; otherwise it passes through its lower endpoint. Thus the actual combinatorial boundary in the terminal cube is z=R_0/(4(k+2)). All other attachment faces are crossed in their relative interiors for terminal coordinates in (0,1). The elementary bound R_0<2(k+1) puts an entire open parameter box of this graph inside the terminal cube.

One fold replaces a newly introduced normal pair (u,v) by min(sqrt(u²+v²),r), where r is the fixed endpoint's normal radius. The cap maps the whole cube into the finite endpoint-sized collar. This map is 1-Lipschitz, fixes the gluing face, and has an isometric section along the endpoint's radial ray. The reverse fold crosses at λ=1/(1+r) and afterwards uses radial fraction (λ(1+r)−1)/r. Applying this rule recursively is essential: a virtual endpoint coordinate 1+r is larger than one, so simply taking its straight segment in the old cube would be wrong. The explicit `unfoldedPosition` recursion proves the correct cube bounds and endpoints. This establishes the metric formula without assuming the desired geodesic itinerary.

## Algebraic lower bound

Over the complex rational-function field in the independent transverse coordinates, the nested radius has degree exactly 2^(k+1). Start with a quadratic radical of trace zero. If β is a trace-zero element of a finite characteristic-zero extension L/K, every intermediate field containing (1+β)² contains β: otherwise the relative minimal polynomial is X²+2X+1−(1+β)², and trace transitivity contradicts trace zero. Thus translating and squaring preserves its generated field. With a fresh indeterminate t, t²+(1+β)² is not a square in L(t). The formal proof first uses integral closedness to reduce a rational-function square root to a polynomial, and then compares its coefficients. Adjoining the new square root doubles the degree, while trace transitivity preserves trace zero. The generator, finite degree, trace and minimal polynomial after transcendental base change are proved for the actual iterated RatFunc/AdjoinRoot fields.

The irreducible polynomial has height-coordinate degree exactly 2^(k+1), and hence total degree at least 2^(k+1). Exact total degree is not needed or claimed. Analytic germs and Gauss's lemma show that the positive real graph patch is Zariski dense in its irreducible algebraic hypersurface. Thus the lower bound is a degree of a component of the genuine cell boundary, not a reducible equation obtained by unnecessary squaring. The final statement is exponential degree at least 2^(d−2) in dimension d with d maximal cubes.

## Prior literature boundary

Ardila–Owen–Sullivant, *Geodesics in CAT(0) cubical complexes* (2012), <https://fardila.com/Articles/cat0.pdf>, §8, studies the algebraic degree of geodesic breakpoint coordinates and gives an S8 example. That does not itself prove unbounded degree of fixed-source vistal boundary components. Hayashi (2018), <https://doi.org/10.4230/LIPIcs.ICALP.2018.78>, gives a polynomial-time approximation algorithm for geodesics; it does not imply bounded algebraic degree of their combinatorial transition loci. These are credited background, not claimed new results.

## Pivot from miller2015.2

The stopping-rule question was screened first. Brunel–Serres, ALT 2024, <https://proceedings.mlr.press/v237/brunel24a.html>, Corollary 13, gives a direct finite-sample PAC guarantee for the same finite-data inductive-mean algorithm. Pischke's 2026 preprint, author PDF <https://nicholaspischke.github.io/papers/slln_random_vector_fields.pdf>, Theorems 3.2–3.4, gives bounds uniform over all n≥m, which also control data-dependent stopping after a minimum horizon. We therefore did not create a new solution package merely specializing these established results.

## Status

**Claimed full resolution.** The paper now contains the concrete cube-to-boundary bridge and the irreducible-degree argument. Root and research agents independently reviewed the field argument, the clipping domain, and the piecewise reverse-fold reconstruction. The exact checks reconstruct 39 rational paths through maximum cube dimension 15 and check 273 segment-length identities; these are regressions, not the arbitrary-depth proof. Seven Lean modules supply 71 independent theorem/lemma targets with matching replay. The pinned Lean build and compiled axiom audit passed for all 71 targets. The formal-source boundary is explicit in `STATEMENT_MAP.md`: classical CAT(0) gluing, quotient path-metric interpretation and the analytic-germ correspondence remain cited mathematical foundations.
