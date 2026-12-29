# Selection and provenance

Review date: 29 November 2026 (America/Chicago).

## Selected question and status

**`king2003.2` — Claimed.** The catalogue classifies this as a theoretical
question in **Tree characterization, compatibility and reconstruction**.
It asks whether subquadratic reconstruction is possible with a bounded
distance cutoff smaller than `4g`, where `g` is edge-depth.  The exact question
appears in Section 7, page 453, of King, Zhang and Zhou, *On the Complexity of
Distance-based Evolutionary Tree Reconstruction*, SODA 2003, pp. 444–453.

The draft gives a complete affirmative answer to that question: every fixed
`ε>0` admits the threshold `τ≥(2+ε)g`, with time and queries
`O(((2+ε)/ε)an²/τ+n log n)`.  For fixed ε this is subquadratic when `τ/a→∞`.
A matching unit-edge indistinguishability family excludes every universal
leading coefficient below two.  The endpoint `τ=2g` and noisy-oracle variants
are further extensions, not missing parts of the stated catalogue answer.

“Claimed” records the complete draft result and proof.  It does not assert
external peer review or Lean kernel acceptance.  The proof source is
locally compiled and axiom-audited.

## Earlier-work screen

The shared checkout and the 251-entry PR inventory for this research round
were screened for the identifier and for bounded-distance reconstruction,
edge-depth thresholds, and the King--Zhang--Zhou problem.  No previous package
or PR on this question was located.  The only broad text match was PR
[#2](https://github.com/vltanh/phylogenetics-open-questions/pull/2), on
fixed-distance bi-rooted quartet consistency.  That problem constrains
distances between reference labels in a tree satisfying quartet constraints;
it is not leaf-distance oracle reconstruction.  The coordinator's final prepublication
refresh covered all 256 open and closed PRs then returned by the connector;
the additional questions were unrelated and no overlap was found.

The earlier, parked `king2003.1` route concerns typical cover sizes under
random tree models.  Its finite cover identities do not answer the present
algorithmic threshold question.  No result from that parked route is claimed
as a new contribution here.

This is a bounded repository and literature screen, not a guarantee about
unpublished work or every differently indexed result.

## Primary-source interpretation and credited results

The [SODA paper](https://csaws.cs.technion.ac.il/~moran/COURSES/papers/king%26ZZ-soda03.pdf)
and [complete technical report](https://shiftleft.com/mirrors/www.hpl.hp.com/techreports/2002/HPL-2002-267.pdf)
were inspected.  The theorem numbering in the draft follows the proceedings
version.  The assumptions retained are binary unrooted trees, known labelled
leaves, unknown internal vertices, real edge lengths at least one, exact
oracle answers at distances at most τ, and undefined answers above τ.

The package credits, rather than reclaims:

- KZZ Section 2 for the oracle and edge-depth definitions;
- KZZ Theorem 5.1 for quadratic bounded-oracle reconstruction at `τ≥2g`;
- KZZ Section 4 for the query lower bounds, including `Ω(n²/τ)`;
- Hein (1989), [DOI 10.1007/BF02459968](https://doi.org/10.1007/BF02459968),
  for exact additive reconstruction in `O(b log b)` for bounded internal degree;
- Kannan--Lawler--Warnow (1996),
  [DOI 10.1006/jagm.1996.0035](https://doi.org/10.1006/jagm.1996.0035),
  for the rooted-triplet reconstruction alternative.

The new ingredient is the uniform restriction bound `g(T|C)≤g(T)+2r`,
together with visible projection minima and independent attachment-fiber
reconstruction.  These permit the existing subroutines to work below the
old `4g` threshold.  The quartet-blob obstruction is presented as an
elementary matching argument, without a separate historical priority claim.

## Recent related work

Fallat, Khodamoradi, Kirkpatrick, Maliuk, Mojallal and Zilles, *Distance-based
Learning of Hypertrees*, [arXiv:2511.22014](https://arxiv.org/html/2511.22014v1),
was checked in Sections 2 and 6.  Its distances count hyperedges and its
bounded-query model queries the complete supplied vertex set.  Internal
vertices are not hidden phylogenetic branch points, and the result does not
supply a cutoff relative to leaf-only weighted edge-depth.  Thus it does
not settle the selected question.

Targeted searches around the original title, bounded distance oracles,
edge-depth and improved thresholds did not locate the theorem proved here.
Ordinary expert bibliographic review remains appropriate before treating
the draft's priority as established.

## Throughput decision

This 2003 question was preferred because one uniform geometric lemma yielded
a concrete algorithmic improvement and a matching leading-constant
obstruction.  After these were established, work concentrated on an aligned
paper, exact checker, source proof review and submission package.  Optional
endpoint and noisy variants were parked.  The separate unsuccessful QFM
screen and other deferred routes are recorded in `RESEARCH_CHECKPOINT.md`.
