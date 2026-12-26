# Historical research selection and boundaries

Date: 2026-11-29. Primary catalogue question: `pardi2015.2`.

This file records the original research selection. Current compiled verification,
source fidelity and Partial scope are documented in [docs/REPORT.md](docs/REPORT.md).

## Initial target and stopping point

We first read `pardi2015.1`, the 2015 conjecture that a funnel-free NELP network
cannot display exactly the same weighted trees as a funnel-free non-NELP
network. The original paper and its full supplementary text were inspected.
The supplement explicitly restricts every edge-length set to be finite.
The 2019 correction is a notice of republication for typesetting errors from
2015; it does not supply a proof or change the conjecture.

Supplementary Lemma 14(ii) is one-sided: open separation of two root-to-leaf
paths in an arbitrary funnel-free network is preserved in an indistinguishable
funnel-free NELP network. Consequently the conjecture already follows when
the potentially non-NELP competitor has singleton edge-length sets. Distinct
paths then first differ through different outgoing edges, so equal-length
paths to the same taxon cannot both map to the unique path in the NELP network.
This is an immediate consequence of the published lemma; we do not claim it
as a new main result.

The general case permits a first difference on the same edge through different
length choices. Later choices can compensate for that difference. No proof or
counterexample for that case was found. We stopped this route rather than
claiming a resolution or packaging the short published corollary alone.

## Pivot and provenance

The parent research agent suggested examining the complexity of recognizing
NELP, which an inference algorithm could use as a canonical-uniqueness
certificate. It first proposed a two-arm SUBSET-SUM construction with
superincreasing codes and one reticulation. That construction was inspected
but not packaged, because the parent then identified a stronger and simpler
reduction from classical Equal-Subset-Sum using a caterpillar with two lengths
per spine edge. This package develops and verifies that exact reduction.

The selected primary row is therefore `pardi2015.2`: canonical inference. The
result is a complexity barrier and an exact pseudopolynomial certificate test,
not a full inference method. The original `.1` conjecture remains parked.

## Literature review

Primary sources inspected:

- Pardi and Scornavacca, PLoS Computational Biology 2015,
  <https://doi.org/10.1371/journal.pcbi.1004135>, including S1 Text, especially
  Definition 2, Supplementary Lemmas 9 and 14, and the canonical-form theorem.
- PLOS Staff correction, 2019,
  <https://doi.org/10.1371/journal.pcbi.1007137>.
- Mucha, Nederlof, Pawlewicz and Węgrzycki, ESA 2019,
  <https://doi.org/10.4230/LIPIcs.ESA.2019.73>: Section 1 credits Woeginger--Yu
  for NP-completeness, and Section 2, page 73:6, explicitly adopts positive
  integer inputs and points to the full version's reduction.
- Woeginger and Yu, 1992,
  <https://doi.org/10.1016/0020-0190(92)90226-L>: bibliographic identity and
  attribution checked; the publisher full text was not available through the
  retrieval path used here. The later primary paper supplies the accessible
  statement relied upon.

Targeted searches for NELP recognition, NELP complexity and equally-long paths
did not locate this precise restricted network formulation. This is a limited
priority check, not a claim that all potentially relevant literature was read.
General equal-subset and dynamic-programming facts are credited as established.

## Exact model restrictions

The hard inputs are length-set networks with a rooted binary caterpillar
topology, **zero topological reticulations**, at most two positive integer
lengths per edge, and binary-encoded integers. Pardi's definition of an ordinary
tree permits only one length per edge; that different input representation has
no such hardness on tree topologies. The representation distinction is essential.

The current theorem does not show hardness for singleton edge lengths on
bounded-level reticulate networks. Nor does it show that all canonical-search
algorithms must explicitly test NELP or that approximate statistical inference
is hard for the same reason.

## Formal and implementation scope

The Lean sources give literal graph adjacency and parent data, structural
certificates, the exact all-endpoint caterpillar path encoding, the complete
finite Equal-Subset-Sum equivalence, a pigeonhole range certificate, a generic
root-prefix argument on weighted arc lists, and the saturated counting and
stabilization identities. The paper explicitly explains the path encoding and
the generic graph-to-adjacency interpretation. It does not assume the desired
network theorem inside an abstract interface.

The NP-completeness of Equal-Subset-Sum, encoding-size analysis, complexity
classes, generic graph-library isomorphisms, Python table extraction and
operation counts are not claimed as Lean-certified. The root-only optimization
uses genuine common-prefix extension, so the DP does not run once per source.
Input validation excludes duplicate edge options. Witness routines store
predecessor pointers and reconstruct only on collision.

## Validation record

`python checks/verify.py` passed: 1,365 caterpillars, 120 additional rooted DAGs,
212,628 ordered endpoint pairs, 540,516 subset pairs, and 1,336 disjoint positive
subset witnesses. The comparisons enumerate literal graph paths independently
of the subset representation and compare every saturated DP table entry.

Lean/Lake compilation, kernel replay, transitive axiom audit, Comparator and
NanoDa were deliberately not executed under the user's no-compilation-needed
workflow. The proof-bearing sources have no admissions or custom axioms;
Challenge placeholders are intentional. External submission and review remain
future actions.

## Independent review before PR

The root agent and a separate sibling agent checked the all-endpoint reduction,
root-prefix proof, saturated recurrence and stabilization, including selected
Mathlib API signatures. Exact literal-graph tests were independently rerun.
Review found an extra O(N*E) cost in input reachability validation; the validator
now builds outgoing adjacency once, preserving the stated table bound.

All 18 complete target headers and shared definitions were checked, metadata
validated against the official v0.4 schema, and all five paper pages visually
reviewed. The header checker finds top-level proof assignments so named
arguments cannot silently truncate a target. Kernel/elaboration checks remain
unexecuted, as explicitly stated throughout the package.
