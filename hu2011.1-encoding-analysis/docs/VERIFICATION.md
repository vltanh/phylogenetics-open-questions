# Verification record

Date: 2026-11-29.

## Completed

- Mathematical review of unique adjacency creation, the explicit completion of
  two disjoint edges, destruction indexing by the new partner, the three-step
  rate comparison, the two-gene exception, and the explicit three-gene
  sharp-constant example.
- Static comparison of 14 Challenge/Solution target signatures, generated from
  the actual library declarations, and byte-for-byte copied definitions.
- Complete proof bodies in the library and Solution, with no proof admissions
  or new axiom declarations. Challenge holes are intentional.
- Exact Python enumeration on all matchings with two through five genes:
  1,068 genomes; 20,256 directed events; 40,512 creation cases; 5,196 destruction
  cases; 900 certificates for integer-valued state-dependent rate functions.
- The finite equality-constraint rate spaces have dimensions 3, 1, 1, 1 for
  two, three, four, and five genes, respectively.
- Independent source audit confirmed matching Challenge/Solution signatures,
  Mathlib-only Challenge imports, and schema-v0.4-valid metadata using the
  official schema from `mathlib-initiative/formalization.yaml`.
- The final five-page PDF, including the optimal-constant theorem, was rebuilt
  and every page visually inspected.

The added sharpness check exhausts all 90 three-gene events: minimum rate 1,
maximum rate 4, and maximum adjacency-gain oscillation 1. The Lean draft
uses finite decisions over all 6^6 maps to classify the fifteen matchings and
over 15^2 * 6^2 candidate comparisons to verify the natural-valued levels.
These finite Lean decisions have not been executed.

The Python DCJ generator independently removes two edges and enumerates both
reconnections. It is compared against the conjugation-based forcing operation
used in Lean. Union-find is exact here: every constraint equates two distinct
event-rate variables, so the number of connected components is precisely the
dimension of their solution space over the reals.

## Not run

Lean compilation, the kernel axiom audit, Comparator, and NanoDa. The user did
not require compilation. The proof source is reviewed, not kernel verified;
elaboration or tactic errors may remain. No claim of Palomar submission,
acceptance, human peer review, or exhaustive novelty certification is made.

## Scope of the formal claims

Every numbered mathematical statement in the paper has matching Lean proof
bodies. “Strong lumpability” is defined by its finite-generator criterion, as
in the paper. The general equivalence with Markov projections for all initial
distributions is cited background, not a hidden assumption of the generator
classification. The algebraic Lean results hold for arbitrary real rate
weights; nonnegativity supplies their interpretation as a Markov generator.
The Python certificate implementation is checked exhaustively in the stated
finite cases but is not formally refined to executable Lean code.
