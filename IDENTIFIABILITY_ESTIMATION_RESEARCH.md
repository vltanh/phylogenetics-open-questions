# Identifiability and estimation: research selection and scope

Date: 2026-11-29. Starting revision: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

The requested `random-notes/questions.tsv` and Fischer reference directory are
now at the repository root. The four packages follow that current layout and
are developed in [draft PR 27](https://github.com/vltanh/phylogenetics-open-questions/pull/27).
Selection used the original articles, the catalogue, and existing pull requests.
Older candidates were examined first; routes without a sound, attainable advance
were recorded and parked. The continuation prioritizes closing an entire question,
then constructive recovery and a characterization covering an infinite family.

## Selected questions and current priority

| Priority | Question and package | Established in the mathematical/source draft | Remaining boundary |
| --- | --- | --- | --- |
| 1 | [`durden2019.3`](durden2019.3-quartet-kmer-overlap/) | For every fixed finite k ≥ 2, distinct quartet topologies have a nonempty open overlap of their six expected k-mer-distance images, with positive finite branch lengths and positive population parameters. An open set of source parameters is ambiguous. | One fixed k at a time in the source's non-ultrametric model with an unknown common population parameter. Full sequence/count laws, a molecular clock, simultaneous multiple k, and quantitative overlap bounds are separate problems. |
| 2 | [`francis2018-identifiability.3`](francis2018-identifiability.3-finite-block-switching/) | Finite-block support recovery under an explicit heterogeneous switching budget; a complete coordinate characterization for nonhalf interior switching matrices; and recovery of the entire rate multiset from an unlabeled matrix for every rate vector in (0,1), including half rates. Exact reconstruction programs accompany the proofs. | The all-interior result assumes the matrix is supplied. The credited HMM bridge requires full rank and distinct emissions, so singular half-rate observation-law recovery remains open. Unknown mutation rates, graph-coordinate attachment, and numerical stability are not formalized. |
| 3 | [`casanellas2017.2`](casanellas2017.2-beyond-state-count-invariants/) | For every κ ≥ 3, n = κ + 1, and positive nonuniform stationary distribution, all Bₙ partition columns are independent. A concrete left inverse recovers their coefficients and supplies a complete, generally redundant family of linear invariants. | The arbitrary-n classification, a minimal symmetry-organized basis, convex-mixture membership, and statistical conditioning remain open. The claimed correction to the published generic dimension statement requires external review. |
| 4 | [`kaehler2017.1`, advancing `.6`](kaehler2017.1-strand-symmetric-fibres/) | Every failure of compositional asymmetry in the positive invertible two-taxon discrete model admits a continuum of observationally equal, pairwise permutation-inequivalent models, preserved after fixed descendant channels. | Full graph recovery and continuous-time embeddability are separate questions. This package is retained from the first batch. |

Each directory contains a manuscript and PDF, a matching Lean source draft,
independent checks, pinned dependencies, and Palomar Challenge/Solution material.
`durden2019.3` is **claimed**, the catalogue's status for a proposed draft
resolution. The other four affected question rows are **partial**. No question
is marked solved, and no external submission or author endorsement is claimed.

## What the continuation strengthens

The Durden–Sullivant package replaces the isolated k = 2 result with a uniform
finite-sum argument. The removable population-to-path derivative ratio has slope
(k − 1)/3 at zero. Two strict opposite-pair inequalities yield invertible quartet
Jacobians and a common inward direction; the local inverse theorem then produces
positive-interior open overlap. The actual all-k model, derivatives, small-fidelity
choice, and normalized expected distances are connected in the Lean draft.
The old k = 2 certificate remains as an independent exact example.

The Francis–Moulton extension squares the supplied switching matrix to expose a
weighted cube through a product-interval equality. Original rates are read from
edge-entry ratios, so repeated rates and rates above one half are allowed.
Identical-row classes remove fair coordinates; their sizes determine the number
of half rates and their quotient recovers the remaining kernel. An explicit
endpoint conjugacy shows why the result cannot cover every rate in [0,1].
The exact program uses O(K³) rational arithmetic operations for a K × K matrix;
K = 2^r, so this is not a polynomial bound in the reticulation count.

The Casanellas–Steel package uses two characters with the same one-pair equality
partition to isolate the discrete-partition coefficient. All other partitions
have at most κ blocks, so injective block labels give a triangular recursion.
This proves linear dimension Bₙ and affine dimension Bₙ − 1, including repeated
unequal frequencies. The DNA case has 52 independent columns. The code works with
the actual partition probability table; full rank is proved, not assumed.

## Older candidates and overlapping work

### Kruskal (1977), questions `.3` and `.4`

The [original scan](https://three-mode.leidenuniv.nl/pdf/k/kruskal19771984laa.pdf),
printed pages 109–110, distinguishes tensor rank from arithmetic straight-line
complexity, called `length`. A tensor-rank substitution argument would not prove
question `.3`. Its arithmetic-complexity version is parked.

The literal conjecture behind `.4` omits a nondegeneracy hypothesis. Zero padding
with I > M leaves zero complexity before and after projection, while its lower
bound adds I − M. A nonzero single-product tensor padded with zero slices gives
a similar obstruction. This is a defect in the stated hypotheses, not a new
identifiability theorem, and is not packaged as a research resolution.

### Existing identifiability work

[PR 16](https://github.com/vltanh/phylogenetics-open-questions/pull/16) already
develops `allman2010.3`, arbitrary-degree network distances, and the six-taxon
split-root exception; [PR 10](https://github.com/vltanh/phylogenetics-open-questions/pull/10)
contains earlier filtered-fibre work. Main also contains covarion and
rate-calibration packages. These are not repackaged here.

The [original GM+I article](https://jarhodesuaf.github.io/papers/GMI.pdf),
Conjecture 10, already computes the four- and five-taxon binary cases behind
`allman2008.1`. Repeating those computations would not advance the arbitrary-tree
ideal-generation problem, which is parked. The experimental direction
`allman2008.3` was not prioritized for this theoretical batch.

A refreshed search found [PR 39](https://github.com/vltanh/phylogenetics-open-questions/pull/39)
on nonsingular symmetric HMM identification. Work on that overlapping route was
stopped; this PR instead proves the switching-coordinate and rate characterization
after transition recovery, plus the explicit finite-block bound. Its directory
was renamed to `francis2018-identifiability.3-finite-block-switching` to avoid the
other PR's path. PR 39 is not used as a verified theorem. The actual external HMM
input is [Alexandrovich–Holzmann–Leister (2016)](https://arxiv.org/abs/1404.4210),
Theorem 1 and Corollaries 3–4, with its full-rank/distinct-emission hypotheses.

### Literature boundaries for the new characterization

[Casanellas–Steel (2017)](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/mixtures.pdf),
published Theorem 1 (preprint version 3: Theorem 15), asserts generic linear
dimension Bₙ − 1 at n = κ + 1. The new argument proposes Bₙ for every positive
nonuniform distribution and identifies the rank-specialization issue in that
proof. Its uniform-distribution result and κ ≥ n result are not challenged.
The binary nonuniform dimension was already established by
[Matsen–Mossel–Steel (2008)](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/mix2.pdf),
Proposition 15, and is credited rather than claimed as new.

The full [EACA 2026 extended abstract](https://www.ugr.es/~eaca2026/EACA2026_proceedings.pdf),
pp. 93–97, was checked. It gives complete tripod/quartet results in its stated
state ranges and an all-n binomial family, while explicitly leaving equations
unidentified; it does not give this n = κ + 1 full-rank characterization.

[Fan–Legried–Roch](https://arxiv.org/abs/2010.14460) gives a different k-mer
inconsistency result about whole count vectors in a two-state model. It is credited
in the quartet paper and does not substitute for the all-k expected-distance
overlap proved here. Primary-source searches found no direct later resolution
of the selected claims; this is targeted literature review, not exhaustive
publication-priority certification. Source model bridges are credited separately
from the new finite algebra and calculus.

## Completed review and verification

Three research agents worked in parallel. Each package received independent
mathematical and source review, followed by integration review. The continuation
closed the all-k bridge, strengthened the matrix result to all interior rates,
and replaced a limited equal-input rank example with the uniform extra-leaf theorem.

| Package | Independent checks completed | Palomar targets | PDF |
| --- | --- | --- | --- |
| Strand-symmetric fibres | 256 root vectors; 576 exact alternatives; 576 descendant-channel comparisons; two symbolic identities | 7 | 5 pages |
| Finite-block switching and rates | 9 actual RM-network target checks; 300 finite-library checks; 101 XOR histories; 86 nonhalf and 25 half-rate matrix cases; endpoint obstruction | 24 | 10 pages |
| All-k quartet overlap | Symbolic all-k coefficients, quotient determinants and inward coordinates; k = 2 through 9 diagnostics; retained 72-entry k = 2 Jacobian and inverse certificates | 16 | 6 pages |
| Extra-leaf equal-input invariants | 5,883 left-inverse identities; 139 probability normalizations; 2,704 entries and exact determinant of a 52-column minor; signed-span and residual checks | 7 | 5 pages |

All **54** Challenge/Solution/library target headers agree at source level.
All four metadata files validate against the official `formalization.yaml`
v0.4 JSON schema. Canonical definition modules are separate from proof modules.
Source scans found no proof placeholders or custom axiom declarations in proof
libraries or Solutions; intentional Challenge placeholders are excluded.
All **26 PDF pages** were built with pdfLaTeX, rendered, and visually inspected.

**Not run:** Lean/Lake compilation, elaboration, kernel checking, transitive axiom
audits, or the Palomar comparator. A source proof is not a kernel verification.
The comparator's standard-axiom allowlist is configuration, not an audited result.
Dependencies and reproduction instructions are pinned for the next validation
stage. No Palomar submission, acceptance, merge, or independent human review is
claimed. AI assistance is disclosed in every manuscript.
