# GDL research: three old questions, three reviewable packages

Research snapshot: 29 November 2026. The current repository places
`questions.tsv` and the reference package
`fischer2025-perfect.3-fixing-taxon-extremum/` at its root; the older
`random-notes/` paths refer to the same catalogue and layout.

## Selection and priority

The first priority is **Vernot's 2008 minimum-loss question**: it asks for a
concrete complexity improvement, has a precise published recurrence, and a
polynomial answer would immediately yield a useful algorithm. Wu–Zhang's
2011 enumeration question has similarly explicit obstacles and a testable
algorithmic target. Doyon's 2008/2009 nonbinary extension is older and broad;
we retain its strongest rigorously specified hard-polytomy case while
recording the unresolved soft-polytomy direction.

| Priority | Question and package | Result in this draft | Boundary |
| --- | --- | --- | --- |
| 1 | [`vernot2008.2`](vernot2008.2-polytomy-loss-inference/) — 2008 | Every source cost table has the form `Γ(F) = b + 1[F ⊄ A]`. Exact minimum and one optimal history take `O(nk)` set-bit operations per polytomy component. All optimal local choices are characterized and composed into a lazy history iterator. | Unit combined losses under the authors' literal PCC recurrence. Different lineages need not share one binary species refinement. Candidate full answer in this convention; novelty and machine verification remain pending. |
| 2 | [`wu2011.1`](wu2011.1-succinct-reconciliation-enumeration/) — 2011 | Budget-independent cost increments, at most five key repairs per edit, and suffix minimum queries yield `O(N log(m+1))` amortized succinct enumeration after preprocessing. Arbitrary nonnegative integer duplication weights are included. | Outputs are a parent record plus one coordinate edit. This is not a worst-case delay bound or a sublinear full-map output bound. Canonical NMC completeness is cited prior work. |
| 3 | [`doyon2008.3`](doyon2008.3-nonbinary-reconciliation/) — also `doyon2009.3` | Concrete hard-event maps have exact joint duplication/loss profiles, a canonical product decomposition, rank minimum/maximum closure and feasible median consensus. Species aggregates use `O(\|G\|\|S\|)` semiring operations. | Binary duplications, arbitrary hard species degree, and hard multifurcating gene speciations. Soft refinements, ILS and multiple duplication events remain outside the model. Partial progress only. |

Three agents developed the questions in parallel. Cross-review checked the
literal source recurrences, biological model boundaries, actual map
semantics, implementation costs and paper–Lean correspondence. In
particular, review corrected the nonbinary loss formula, distinguished
combined losses from losses in a common refinement, and removed avoidable
witness-copying overhead. Each package records its remaining obligations.

## Relation to existing work in this repository

This branch does not duplicate [PR #21](https://github.com/vltanh/phylogenetics-open-questions/pull/21),
which already treats `doyon2008.2`, `doyon2009.1`, `legried2023.6`,
`legried2023.10`, `sanchez2024.1` and `sanchez2024.2`. Its recorded next
directions include the questions developed here. Earlier broad GDL questions
about transfer, species-tree inference, and uncertain gene histories require
different models or overlap existing research; age alone does not make them
better immediate targets. Primary sources and targeted later-literature
checks are documented in the individual papers and audit notes.

## What is verified, and what is pending

These are **source-reviewed Lean proof drafts, not compiled Lean results**.
The requested workflow did not require compilation. No kernel acceptance,
axiom audit, Comparator run, Palomar acceptance, independent human review,
or source-author endorsement is claimed. `Draft` in `drafts.tsv` preserves
that distinction; `claimed` in `questions.tsv` means a research claim in the
specified output/model convention, not a published resolution.

Each directory contains a PDF/TeX paper, Lean sources, exact matching
Challenge/Solution targets, a pinned toolchain and dependency manifest,
Comparator configuration, formalization metadata, executable algorithms,
independent finite checks, a submission guide and a self-contained Palomar
source archive. Numbered mathematical claims have an explicit theorem map.
Implementation resource bounds and cited background results are identified
separately; none is silently replaced by a stronger Lean claim.

| Package | Computational checks | Palomar targets |
| --- | --- | ---: |
| Vernot | 56,453 literal recurrence states; 933 states comparing all optimum outputs (1,893 histories); 176,128 local choice checks; full-tree examples, a 10,000-child polytomy and a 4,001-node caterpillar | 16 |
| Wu–Zhang | 8,568 instances and 21,369 output comparisons; complete assignment enumeration, local increments, undo restoration and traversal counters | 9 |
| Doyon | 972 instances, 666 complete maps, 595 nonzero coefficients, 3,092 min/max pairs and 822 valid sampled outputs | 11 |

`scripts/check_gdl_drafts.py` checks exact Challenge/Solution signatures,
target registration, theorem-free local Challenge dependencies, proof
admission scans and optional official v0.4 metadata-schema validation.
The per-package receipts report which checks ran and which did not. These
checks support source integrity; they cannot replace Lean elaboration.

## Next work in order

1. Obtain specialist review of the Vernot recurrence interpretation and the
   compression's literature priority; then check the Lean drafts with the
   pinned toolchain. A common-resolution constraint or nonuniform loss costs
   would be a separate problem, not an automatic corollary.
2. Check the Wu traversal against the full paper in Lean, then formalize the
   segment-tree implementation and its resource bound. Constant amortized
   time and logarithmic worst-case delay are still open here.
3. Specify output identity for soft nonbinary reconciliation before counting:
   binary refinements and maps after contracting refinements are different
   objects. The present hard-polytomy result is the checkpoint, not a claim
   to have solved this broader extension.
