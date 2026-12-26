# Positivity and negative coefficients of generalized Pauplin indices

**Status: Partial** for catalogue question `moulton2024.8`. The positivity-preserving extension of Moulton--Spillner--Wicke Theorem 7.2 fails, even when every singleton split is present. Their broader request for other generalizations remains open.

## Complete criterion in a broad subclass

For a maximum independent system on `n >= 5` taxa containing **every singleton split** and otherwise only two-taxon splits, its generalized Pauplin coefficients are nonnegative **if and only if `n = 5` and each taxon belongs to exactly two selected pair splits**. In the positive case, the pair vector is `1/2` on selected pairs and zero elsewhere. Five selected pairs forming a cycle give an example.

This characterizes every full all-singleton basis at five taxa. A stronger local obstruction applies at any order, even with larger splits present: a taxon in three selected pair splits forces a negative singleton-row coefficient.

## Explicit obstructions

For every `n >= 5`, let `H` be a triangle on `a,b,c` with the other `n-3` vertices attached to `a`. Take every singleton split and every two-taxon split whose pair is **not** an edge of `H`.

- This is a full independent basis with `n(n-1)/2` splits. An explicit two-sided inverse reconstructs the entire pair vector from arbitrary cut values; rank is proved, not assumed.
- Its unique generalized Pauplin matrix has coefficient `-(n-1)(n-4)/8` at the singleton-`b` row and taxon `c`.
- Scores remain unbounded below even with every split weight strictly positive and their sum equal to one.
- More generally, all-singleton systems with more than `n` two-taxon splits cannot have a nonnegative generalized Pauplin matrix. Consequently **every** maximum independent basis containing every singleton split and otherwise only two-taxon splits fails positivity for `n >= 6`.

The five-taxon example has coefficient `-1/2`. A different choice of right inverse cannot repair it because a full basis has a unique inverse. Other diversity indices remain possible.

## Deliverables

- `docs/paper.tex` and `docs/paper.pdf`: manuscript with full proofs and paper-to-Lean map.
- `lean/NegativePauplin/`: cut matrix definitions and proofs.
- `lean/palomar/NegativePauplin/`: independent Challenge, Solution, comparator configuration and v0.4 metadata.
- `checks/verify.py`: independent exact-rational construction of literal cut matrices, inversion checks, positive-weight examples, and bounded enumeration.
- `SELECTION.md`: repository and literature audit, limitations, and parked Coronado investigation.
- `submission/`: reproducible submission archive and manifest.

## Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The rational checker constructs the split matrix directly and tests reconstruction. It enumerates the four-taxon bases and the five-taxon bases containing every singleton and five pair splits.
