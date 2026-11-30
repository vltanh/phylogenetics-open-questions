# Source and repository audit

Audit date: 2026-11-29. Target: `grunewald2018.1`.

## Original source

S. Grünewald, K. T. Huber, V. Moulton and M. Steel, *Combinatorial properties of triplet covers for binary trees*, Advances in Applied Mathematics 99 (2018), 59–82.

- DOI: https://doi.org/10.1016/j.aam.2018.04.002
- Author PDF: https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/combinatorial_properties.pdf
- Alternative author manuscript: https://ueaeprints.uea.ac.uk/id/eprint/66773/1/triplet_cover_elsearticle_2018_04_10.pdf
- arXiv: https://arxiv.org/abs/1707.07908

The source PDF was read and the relevant pages inspected visually. Published page 73 defines a 2-tree decomposition using blocks with at least three vertices, coverage of every vertex, and an edge partition. Strictness means that every triangle lies in a block. It does **not** require the total number of block triangles to be `n-2`. Page 77 asks the catalogue question for 2-connected graphs and block intersections of size at most two. The standing tree convention is binary (Section 3.1, published page 67).

Theorem 3.4(i) identifies graph triangles with supporting triples. Thus sparse covers use **all** graph triangles, not an arbitrarily selected subfamily. Proposition 4.2, as stated for arbitrary decompositions, inserts `sum_i(|W_i|-2)=|W|-2`; this is the extra identity refuted by the first example.

The question is about graph existence. The negative examples do not challenge reconstruction from an already existing triplet cover, and the paper makes no such claim.

## Required external theorem

A. Dress and M. Steel, *A Hall-type theorem for triplet set systems based on medians in trees*, Applied Mathematics Letters 22 (2009), 1789–1792, Theorem 1.1.

- DOI: https://doi.org/10.1016/j.aml.2009.07.001
- Author PDF: https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/dress_steel.pdf
- arXiv: https://arxiv.org/abs/0906.4271

For a triple family with union X, a binary X-tree with injective median map exists exactly when every nonempty subfamily F satisfies `|union F| >= |F| + 2`. We use necessity for the 21-vertex counterexample and both directions only for the credited recognition criterion.

## Repository overlap, explicitly excluded from novelty

The repository already contains `huber2017-minimum.1-minimal-triplet-cover-graphs`, whose paper Section “Sparse graphs” gives the same sparse-cover existence criterion as our credited proposition. Its main contribution is an exponential subset recurrence for general inclusion-minimal cover graphs; its eight-leaf examples are realizable graphs with 14 edges, distinct from our 12-edge obstruction. We do not claim that criterion, the general recognition problem, or that earlier work as new.

Direct inspection of that paper, README, recognizer, verification file and Lean module found no response to `grunewald2018.1`, no cycle-necklace obstruction, and no count-repaired 21-vertex example.

The root audit searched 120 origin refs before an environment reset, retained the exclusion results, and independently retrieved all 285 pull requests then available (open and closed). The recreated checkout was main commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`. Exact IDs and semantic terms (strict 2-tree decomposition, sparse triplet cover, necklace, the source title) were searched in root paths and PR titles/bodies. No prior attempt on this exact question was identified. The related already-worked `huber2017-minimum.1` was excluded as a target.

## Literature search

Queries included:

- `"strict 2-tree decomposition" "triplet" counterexample`
- `"Combinatorial properties of triplet covers" erratum correction`
- `"Grünewald" "sparse" "2-connected" "cover" 2018`
- Source title, question wording, Hall-median theorem title and sparse-cover realization variants.

The returned primary author/publisher materials confirmed the original question and the published Dress–Steel input. No erratum or later solution to the exact question was found in this targeted search. We therefore use **Claimed**, not a claim of exhaustive priority certification.

## Initially investigated but not pursued

- `bandelt1992.1`: excluded because repository PR #12 already treats the Berry–Bryant correction.
- `warnow1994.3`: no new result. The published Kannan–Warnow bound is `O(4^r n k^2)`; it does not imply `O(C_r n^2 k)` without an extra relation between k and n. Duplicate-column compression does not supply that relation. See the research checkpoint.

Final remote-name recheck: 331 branch heads were listed before publication. No branch name identified this exact question; the Pachter parametric-reconstruction branch and Delucchi split-consensus branch address different catalogue questions. Exact question-ID PR searches were repeated before publishing. This final name check supplements the earlier content/PR audit; it is not a claim that all 331 branch trees were re-read.
