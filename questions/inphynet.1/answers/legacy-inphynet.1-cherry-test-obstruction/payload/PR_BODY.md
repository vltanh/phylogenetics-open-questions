## Question and status

`inphynet.1` asks for alternative pairwise dissimilarities that consistently reconstruct a displayed-tree
backbone. **Partial for the catalogue question; Claimed for six complete results about the stated
sufficient criterion.** One directory only: `inphynet.1-cherry-test-obstruction`.

## Why the criterion needs repair

InPhyNet version 5 (October 10, 2026), Theorem 1, tests strict four-point inequalities only at the
original cherries of the target tree. The cited classical NJ argument assumes an additive metric for
the generating tree; it does not establish this more general condition.

This PR supplies a positive six-taxon tree metric that satisfies every original-cherry inequality,
with slack at least two, but uniquely forces the wrong first join: `q(cd)=-36`, compared with `-32`
for either target cherry. All four complete tied NJ runs return the different, three-cherry input tree.

## Complete results

- On positive additive inputs, the original tests characterize inclusion of the target's cherry splits.
- Testing the full displayed-quartet profile characterizes equality of all split encodings, providing
  an exact repair in that additive class.
- Explicit six-taxon metric obstruction and all NJ outcomes.
- A complete positive parameter family, allowing arbitrary positive pendant lengths, with an exact
  characterization of when the wrong pair is an NJ minimum or the unique minimum.
- Every symmetric zero-diagonal perturbation smaller than `1/3` remains a metric, passes the tests,
  and forces the wrong first join. This radius is sharp for that unique-first-join certificate.
- Six taxa are minimal: the source condition suffices on four or five taxa, even for arbitrary real
  symmetric zero-diagonal dissimilarities.

The counterexample targets the literal deterministic sufficient condition. It does **not** show that
AGID on the target species tree converges to this matrix, nor establish blanket inconsistency of the
implemented InPhyNet pipeline. The full-quartet repair is restricted to positive additive inputs.
The nonempty-constraint application is source-audited; Lean models NJ and split encodings, not all
InPhyNet eligibility/reticulation bookkeeping.

## Prior work and audit

All 402 fetched remote refs, cross-question notes, all-state PR searches and primary literature were
screened before selection. No previous original `inphynet.1` attempt or published correction of this
specific condition was found. Source version and theorem hypotheses were independently checked.
The source's existing AGID inconsistency result is credited, as are classical additive NJ theory,
compatible split representations, Atteson’s radius theorem and NJ-cone descriptions.

## Deliverables and validation

Paper TeX/PDF; exact graph/path checker; matching admission-free Lean draft; independent 27-target
Palomar Challenge/Solution, official v0.4 metadata, comparator, axiom audit and dependency pins.

Independent checks cover 123 literal labeled trees, 11,259 ordered tree pairs, four complete NJ traces,
113 linear certificate forms, the exact radius/boundary and 64 positive-family instances. Another
agent independently reviewed all six results and the source's actual hypotheses. All 27 interfaces
and shared definitions match; admission scan, dependency pin and official metadata validation pass.

**Lean compilation, kernel replay, Comparator/NanoDa, human expert review and external Palomar
submission have not been performed.** This is a mathematically/source-reviewed proof draft.
