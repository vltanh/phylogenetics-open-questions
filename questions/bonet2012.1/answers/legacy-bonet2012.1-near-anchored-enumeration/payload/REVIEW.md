# Review receipt

## Mathematical and interface review

The coordinating agent separately reviewed the exceptional-quartet disjunction,
its laminar-cluster proof, and the use of overlapping branch choices only as a
feasibility oracle. The insertion search has a unique reverse-deletion history;
its full-prefix triple query rejects exactly prefixes without a compatible
extension under the two stated classical background contracts. The delay bound
counts at most quadratic many tested nodes between outputs, with polynomial
per-query work and polynomial storage. The same scope appears in the paper and
independent Challenge/Solution.

Review led to these concrete corrections before publication:

- Restrict BUILD correctness to proper triples on the specified taxon set and
  prove that branching and prefix triples satisfy that precondition.
- Derive the actual prefix completion oracle from the reduction and the explicit
  rooted-prefix property; the main theorem does not assume the desired final
  completion predicate without this derivation.
- Correct the supplied-solution corollary to say that some solution outside a
  set of size s occurs among the first s+1 outputs, if such a solution exists.
  Include the exact finite-set corollary as a formal target.
- Repair source-level equality handling in the empty insertion case and a
  freshness inequality direction.
- State n >= 4 explicitly and keep binary, leaf-labelled solution semantics.

## Executable and visual checks

The independent checker generates unrooted graph trees by edge subdivision and
uses the four-point distance criterion for the expected quartet table; it does
not use BUILD as the truth oracle. All 4,096 rooted-triple systems on four rooted
taxa, 1,085 complete solution-set comparisons, and 1,085 uniqueness comparisons
pass. Checks also cover 819 insertion/restriction cases, 540 quartet disjunctions,
and an 18-taxon instance with one exceptional quartet and a unique solution.
See `checks/verification.json` for the exact receipt.

The 19 Challenge theorem headers and shared definitions are synchronized with
the library and Solution. The paper was rendered with Poppler; both authoring
and coordinating agents visually inspected the four pages. No clipping or
unreadable layout was observed. Metadata passes the v0.4 schema and additional
Palomar provenance checks.

## Scope and remaining validation

All Lean proofs are complete source drafts, deliberately uncompiled. No kernel
replay, executed dependency-axiom audit, Comparator/NanoDa run, Palomar submission
or human expert endorsement occurred. Source checks cannot guarantee elaboration.
BUILD correctness on proper triples and standard binary-prefix identification
remain explicit background contracts. Runtime traversal and Python extraction
are not formal machine-cost or compiler proofs.

The initial generic all-optimum-DAG route was stopped after the primary
literature showed that its core enumeration/counting result was already known.
The scoped near-anchor literature search found no equivalent parameterization,
but historical priority is not established. The broader practical-scaling and
cBetweenness parts of the question remain open here.

## Distinct cross-review

The missing-quartets research agent independently traced proper-oracle inputs,
canonical insertion, reverse deletion, prefix pruning, polynomial delay and the
s+1 stopping rule, finding no mathematical blocker. Its one representation
clarification is now explicit in the paper and proof map: Lean keeps both pair
orientations of a rooted triple, while the Python representation normalizes
them. This changes a constant factor only, not semantics or the cubic bound.
