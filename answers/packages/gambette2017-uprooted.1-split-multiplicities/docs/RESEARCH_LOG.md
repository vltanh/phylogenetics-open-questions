# Selection and research log

Repository base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

The question list, every fetched remote branch's top-level directories, and the first 100 current PRs were screened for overlap. The primary question `gambette2017-uprooted.1` had no existing directory or PR. The reference layout is `fischer2025-perfect.3-fixing-taxon-extremum`.

## Priority and parallel work

Old untouched candidates were considered first. Nodal diameters (2009), Asano's network distance algorithms (2012), and LST geometry (2016) were delegated separately. The coordinating track investigated the 2017 multiset-equivalence question because it admits a broad reconstruction characterization.

| Candidate | Decision and established facts | Remaining issue |
|---|---|---|
| `cardona2009-metrics2.1/.2` | Parked after a bounded attempt. The source's nodal metric uses directed LCSA-to-leaf lengths, not ordinary leaf-path distance. Opposite rooted caterpillars suggest the exact binary-tree formula `(n^3-7n+6)/3`; enumeration through seven leaves agrees. This is exploratory evidence and is not a theorem of this paper. | An all-shape extremal proof; TCTC networks need a separate argument. |
| `asano2012.6` | Excluded: the source authors' 2012 follow-up records Guillemot/Gambette's reduction from k-Consecutive Ones giving NP-hardness. | Do not republish known hardness as a new result. |
| `asano2012.2` | Excluded: existing PR #10 already gives certified cross-order interval fingerprints and rectangle-count verification. | Avoid duplicate work; the separate agent pivoted to the μ half of `.3`. |
| `huber2015-spaces.1` | Excluded: existing PRs #6/#18 address largest LST neighborhoods. | Not part of this batch. |
| `huber2015-spaces.2/.9` | Parked: a displayed-tree projection fails locally when the deleted cycle edge meets a swapped port. A generic rewrite-entropy route would need a real encoding theorem. | Exact isometry/diameter proofs were not obtained. The separate agent pivoted to `janssen2021.1`. |
| `gambette2017-uprooted.1` | Chosen: actual bond contraction identity, complete independent multiplicity choices, reconstruction, fibre count and distance. | Graph-class bridge formalization and specialist novelty review; broader level-two and minimum-support questions remain separate. |

## Primary-source audit

- [Gambette–Huber–Scholz, 2017](https://doi.org/10.1007/s11538-017-0318-x), [open full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC5552900/): exact minimal-cut convention, operations R1/R2, Corollary 2 and the explicitly posed multiset question.
- Source-author follow-up on [minimum spread](https://phylonetworks.blogspot.com/2012/10/an-open-question-about-computational.html): the Asano route was already answered.
- [PR #10](https://github.com/vltanh/phylogenetics-open-questions/pull/10): existing Asano `.2` work.
- Searches for one-nested multiset split equivalence and split multiplicities did not identify a later complete theorem. A source-author statement promises treatment elsewhere, so absence in search results is not a proof of novelty.

## Rejected shortcuts

- Contracting pendant bridges would destroy labelled leaves and gives a false characterization.
- Recomputing eligible edges after each contraction is unsafe: an originally tree-to-tree bridge may acquire a cycle endpoint while still carrying a unique split cut.
- Assuming the desired graph profile inside a representation certificate would not prove the graph-to-coordinate bridge. The Lean library instead constructs quotient vertices, proves walk/cut preservation, counts actual bonds, and derives the decoder input.
- Treating four-taxon or other bounded enumerations as the proof of the unrestricted result is not justified. The tests are supplementary.

## Continuation: structural hypotheses

The graph proof was strengthened with three source-reviewed modules. `CyclePort`
constructs a second genuine bond from an unlabelled degree-three port and an actual
walk around the cycle. `LeafSeparation` proves that a nonempty vertex set with at
most two boundary edges contains a label, using minimum degree and hereditary
edge sparsity; it then derives distinct bridge shores. `Structural` combines
these into support preservation and exact contraction recovery. No split injection,
redundant multiplicity or graph-to-profile formula is assumed in that combined result.

The remaining structural work is canonical support construction, extraction of the
sparsity/port data, simultaneous-contraction class closure and the global isomorphism
correspondence. These are explicit hand applications. The formalization was not
compiled.

## A checked obstruction to allowing triangles

Trying to remove the source's girth-at-least-four restriction gives a six-taxon
counterexample. For `i=1,2,3`, both graphs contain a triangle on `a_i,b_i,c_i`,
with leaves `x_i` at `b_i` and `y_i` at `c_i`.

- Graph A joins `a_1,a_2,a_3` by three bridges to one new central vertex.
- Graph B joins `a_1,a_2,a_3` by a central triangle.

Both are simple cacti and every internal degree is at least three. Their six
pendant splits and three cherry-complement splits all have multiplicity two.
For a cherry split, A contributes its bridge and an outer-triangle pair; B
contributes an outer-triangle pair and a central-triangle pair. The graphs have
different vertex counts (16 versus 15) and cycle ranks (3 versus 4), so they are
nonisomorphic despite identical complete split multisets.

`checks/triangle_obstruction.py` exhausts every connected bipartition, without
assuming the cactus bond classification, and verifies exactly 18 bonds in each
graph. The literal graphs and all bonds are in `checks/triangle-counterexample.json`.
This is a hand-reviewed and exhaustively checked scope obstruction, not a
numbered paper theorem or a Lean claim; no historical-priority claim is made.
It does not contradict the structural theorem for contractions of one fixed graph,
and it explains why its wider graph applicability does not imply unrestricted
network reconstruction.


## Integration verification — 30 November 2026

The pinned project now builds. All 29 original targets pass independent Lean and NanoDa comparison, and all 361 library/Solution declarations pass the executable axiom audit. The 74 original theorem statements and mathematical definitions were preserved. Compatibility repairs, source/literature review, exact graph reruns and artifact checks are recorded in [VERIFICATION.md](VERIFICATION.md). The canonical cactus/class bridge remains the stated formalization boundary. The unpublished result retains Claimed status.
