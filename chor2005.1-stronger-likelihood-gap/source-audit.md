# Source, novelty, and reduction audit

Audit date: 2026-11-30 UTC. Repository baseline:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Catalogue row

`chor2005.1`, gene-tree / **Maximum likelihood**, 2005, theoretical, open problem:

> Find a larger ε for which approximating log-ML within a factor 1 + ε is NP-hard
> (the paper proves it for ε < 0.00175).

Source: Chor–Tuller, *Maximum Likelihood of Evolutionary Trees: Hardness and
Approximation*, [doi:10.1093/bioinformatics/bti1027](https://doi.org/10.1093/bioinformatics/bti1027),
Section 1, p. i97. The root catalogue is deliberately unchanged; this PR adds one
question directory only.

## Prior-work conclusion

**The request for some larger constant already follows from literature.**
Hauptmann–Lamp's explicit binary-parsimony ratio `359/358`, combined with
Roch's arbitrarily small-loss transfer, already exceeds Chor–Tuller's original
`571/570`. The stronger `250/249` in this packet follows from reusing the exact
general-graph reduction with the stronger four-regular gap. It is a literature
corollary with explicit constant and normalization accounting, not a new PCP or
new vertex-cover hardness construction.

Primary-source searches covered the source titles and authors; binary maximum
parsimony and Hamming/rectilinear Steiner hardness; the exact strings
`1951/1946`, `250/249`, `1.002569`, and related approximation terms; recent
Steiner approximability literature; and the external fixed-tree CFN preprint
[arXiv:2611.15784](https://arxiv.org/abs/2611.15784). Exact-number searches did
not locate a prior phylogenetic statement of these two endpoints. That negative
search is not a novelty proof, and no best-known or first-result claim is made.

## Primary inputs, versioning, and scope

1. **Chor–Tuller (2005/2006).**
   [Bioinformatics paper](https://doi.org/10.1093/bioinformatics/bti1027) and
   [JACM author manuscript](https://www.cs.tau.ac.il/research/tamir.tuller/Publications/ML.pdf),
   Theorem 5.11. The normalized likelihood omits the uniform-root factor.
   The sparse reduction is stated for maximum degree three. Its source proof
   uses bounded canonical subtrees, cuts of size roughly `log log n`, and a
   total lower-order loss. We do not extrapolate it to degree four. The
   dangerous-neighborhood constant printed as `8^4` must not be transcribed
   as `84`. The auxiliary inequality `n ≤ m` does not hold for every
   maximum-degree-three graph, but it holds for the cubic regular instances
   used here (`m = 3n/2`). The theorem is uniform, so the graph size may be
   increased after the approximation slack is fixed.

2. **Chlebík–Chlebíková.**
   [Journal DOI](https://doi.org/10.1016/j.tcs.2005.11.029),
   [university publication record](https://researchportal.port.ac.uk/en/publications/complexity-of-approximating-bounded-variants-of-optimization-prob/),
   [accepted author manuscript](https://pure.port.ac.uk/ws/portalfiles/portal/1887750/3DM_JOURNAL_revision_old.pdf).
   Journal publication is **4 April 2006**, TCS 354(3):320–338. The linked
   manuscript's generated header reads **5 June 2008**; this is a version-date
   discrepancy, not a reason to cite the journal as 2008. Theorem 16 gives
   `h ≤ 40.4` for cubic and `h ≤ 21.7` for quartic gadgets with `|V(H)|=2M(H)`.
   The proof of Theorem 17 displays the separate yes/no densities used here;
   Corollary 18 permits regular graphs. Using only a quoted approximation
   ratio would lose the edge-density information needed by the reduction.

3. **Hauptmann–Lamp (2008).**
   [Author-hosted CS Report 85299](https://theory.cs.uni-bonn.de/ftp/reports/cs-reports/2008/85299-CS.pdf),
   [author publication list](https://theory.informatik.uni-bonn.de/hauptman/).
   Actual title: *Approximability of Selected Phylogenetic Tree Problems*.
   Actual authors: Mathias Hauptmann and Marlis Lamp. It is not the Alon–Chor–
   Pardi–Rapoport paper *Approximate Maximum Parsimony and Ancestral Maximum
   Likelihood*. Lemma 2.2 permits arbitrary bounded-degree graphs and includes
   the all-one terminal; complementing bits gives our all-zero convention.
   Its constructive result gives `OPT_MP = m + τ(G)`.

   The source has minor accounting/sign errors: the improved instance has
   `m+1` terminals, not the `m` reported in the subsequent theorem statement;
   `OPT_MP ≤ (B+1) OPT_VC` is an inequality, not an equality; and the error
   inequality must be `|U|−OPT_VC ≤ length(T)−OPT_MP`. We use the equality
   and monotone transformation proved before these slips, not the slips.

4. **Roch (2006).**
   [Primary arXiv manuscript](https://arxiv.org/pdf/math/0504378), Proposition 1.
   The arXiv version marker is September 2005 although the current generated
   PDF carries a 2018 date; the journal publication is 2006. Definition and
   Theorem 1 explicitly restrict the approximation claim to
   `-log(2^k P)`. For each fixed target ratio, choosing a sufficiently large
   fixed integer padding exponent gives an explicitly polynomial number of
   sites. The returned tree's parsimony score can be computed without solving
   its branch-length maximum-likelihood problem.

5. **Fleischmann–Gavva–Karthik C. S. (2025), nearby result.**
   [TheoretiCS article](https://theoretics.episciences.org/15104),
   [full primary PDF](https://theoretics.episciences.org/15104/pdf),
   DOI `10.46298/theoretics.25.4`, Appendix A.2, Theorems A.5–A.7.
   The explicit `1.004` result is for **discrete** Hamming/rectilinear Steiner
   tree with allowed facilities. It cannot alone be applied to unrestricted
   binary ancestral sequences. Hauptmann–Lamp's exact unrestricted equality
   is the additional bridge used here. The
   [2022 DIMACS project listing](https://reuapp.dimacs.rutgers.edu/2022/projects.php)
   advertises this quartic-gap direction; the redesigned individual project
   page mangles `1.004` as `104`. We use the published paper for its precise
   problem scope.

## Counts, coefficients, and normalization

For a `d`-regular source graph with `n` vertices, `m=dn/2` edges, the incidence
alignment has `m+1` taxa and `n` sites. The added zero taxon is a terminal,
not an extra constant *site*. All nonzero taxon rows have exactly two ones.
Binary resolutions and leaf attachment of internal terminals use zero-length
edges and preserve parsimony. Likelihood smoothing handles the corresponding
closed-to-open parameter-domain issue.

| Degree | Source `h` bound | Yes coefficient after adding edge cost | Limiting factor |
| --- | --- | --- | --- |
| 3 | `202/5` | `8h + 66` | `1951/1946` |
| 4 | `217/10` | `10h + 32` | `250/249` |
| 5 | `207/10` | `12h + 38` | `1437/1432` |
| 6 | `207/10` | `14h + 30` | `1604/1599` |

The first row feeds the published sparse-likelihood theorem. The other rows
feed parsimony followed by Roch. Degree four is strongest among these audited
choices. No degree-four sparse-likelihood theorem is silently assumed.

Ordinary cost is modified cost plus `k log 2`. In the cubic reduction `k=n`,
which is lower order than `n log n`. In Roch's construction `k` includes a
large polynomial number of constant sites. Its root term can dominate the
gap; multiplying every instance likelihood by the same data-dependent factor
does not preserve multiplicative approximation guarantees.

All statements use strict factors below their limiting endpoints. Source
slack, analytic error, and numerical evaluation error are chosen in that order
and remain fixed constants. Explicit instance size is polynomial for each
fixed ratio. Rational output probabilities allow polynomial-precision pruning
and logarithm evaluation; an exact real-number oracle is unnecessary.

## Formal-review boundary

The Lean files prove the new numbered propositions and the quantitative
smoothing theorem in the paper, with exactly their stated hypotheses.
External combinatorial/complexity theorems are neither axioms nor hidden
assumptions packaged as conclusions. The logical approximation-transfer
statement quantifies over arbitrary predicates and makes its reduction
premise explicit. The full NP-hardness claim depends on the cited sources
outside Lean. The files are a manually reviewed draft and have not been
compiled or kernel checked.
