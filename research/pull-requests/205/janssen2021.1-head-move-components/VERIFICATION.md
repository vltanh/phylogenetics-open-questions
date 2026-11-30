# Verification record

## Passed source and mathematical review

- A separate agent checked the actual Janssen distance-1 definition, the unique
  one-cycle decomposition, all target-arc cases, exterior invariance, and the
  transfer/permutation/flattening argument.
- A separate agent reviewed the Lean source, `List.Perm` induction signatures,
  quotient exterior trees, preservation arguments and final signature theorem.
- A separate agent reviewed the literal graph extension: fresh-vertex semantics,
  exact radius exhaustion, patch extraction, neighbor permutations, acyclicity
  rankings, and the final legal-move statements. It also checked root reachability
  by rank induction against the pinned `Nat.card_pos_iff` statement.
- Both child choices are explicit local split constructors. Reflection is a
  coordinate isomorphism, not a paid graph move.
- `autoImplicit=false` is respected by explicit universe/type variables.
- The proof library and standalone Solution contain no `sorry`, `admit`,
  `native_decide`, or custom axiom declarations.
- All 82 theorem headers and all shared definitions match the independently
  generated Challenge/Solution. The Challenge has 82 intentional holes; the
  Solution has zero. Twenty-three named results are selected by the comparator.

## Passed independent finite checks

The checker enumerated **3,056 distinct literal binary rooted networks** and
**10,016 directed nontrivial distance-1 adjacencies** through five taxa.
For every network it checked both directions of the raw/coordinate neighbor
correspondence, exact component membership, the independent production
classifier, and every primitive step of the normalization trace.

| Taxa | Networks | Directed edges | Components | Maximum tested normalization length |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 2 | 2 | 1 | 1 |
| 3 | 21 | 48 | 4 | 14 |
| 4 | 228 | 666 | 23 | 43 |
| 5 | 2,805 | 9,300 | 186 | 88 |

The normalizer's finite trace checks are not a proof of a general shortest-path
bound. The arbitrary-size connectivity theorem is proved by induction in the
source draft, independently of this census.

## Literal graph extension checks

`python3 checks/literal.py` passed an independent fresh-vertex implementation
against the proposed graph edits, degree invariance, and fixed exterior edges:

- 8,192 split contexts and 8,192 swap contexts;
- all 144 acyclic six-vertex split backgrounds;
- 9,216 raw local-radius equivalences;
- 6,400 raw fresh-vertex surgery identities;
- a valid binary tier-one counterexample to an unguarded swap theorem.

The general context sample is deterministic and broad, not exhaustive over all
graph sizes. Only the stated six-vertex acyclic split-background check is exhaustive.
The complete first-tier census above is a separate check. None is kernel verification.

## Package checks

The official metadata v0.4 JSON schema is used for validation. Archive payloads
and SHA-256 checksums are checked after generation. The final manuscript
pages are rendered and visually inspected before the package is handed off.

## Not run / not claimed

- Lean compilation or elaboration.
- Lean kernel verification and actual axiom-dependency inspection.
- Comparator, NanoDa or other independent kernel replay.
- Global cycle extraction, full coordinate/graph isomorphism, the swap frontier
  ranking derived from that decomposition, or verified Python code.
- Independent human review, exhaustive novelty certification, source-author
  endorsement, Palomar submission or acceptance.

This record reports source-level and mathematical checks. It must not be described
as a compiled or kernel-verified proof.
