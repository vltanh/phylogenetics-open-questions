# Negative generalized Pauplin coefficients on maximum independent split bases

**Status: Partial** for catalogue question `moulton2024.8`. The positivity-preserving extension of Moulton--Spillner--Wicke Theorem 7.2 fails, even when every singleton split is present. Their broader request for other generalizations remains open.

## Result

For every `n >= 5`, let `H` be a triangle on `a,b,c` with the other `n-3` vertices attached to `a`. Take every singleton split and every two-taxon split whose pair is **not** an edge of `H`.

- This is a full independent basis with `n(n-1)/2` splits. An explicit two-sided inverse reconstructs the entire pair vector from arbitrary cut values; rank is proved, not assumed.
- Its unique generalized Pauplin matrix has coefficient `-(n-1)(n-4)/8` at the singleton-`b` row and taxon `c`.
- Scores remain unbounded below even with every split weight strictly positive and their sum equal to one.
- More generally, all-singleton systems with more than `n` two-taxon splits cannot have a nonnegative generalized Pauplin matrix. Consequently **every** maximum independent basis containing every singleton split and otherwise only two-taxon splits fails positivity for `n >= 6`.

The five-taxon example has coefficient `-1/2`. A different choice of right inverse cannot repair it because a full basis has a unique inverse. Other diversity indices remain possible.

## Deliverables

- `docs/paper.tex` and `docs/paper.pdf`: manuscript with full proofs and paper-to-Lean map.
- `lean/NegativePauplin/`: theorem statements and proof draft.
- `lean/palomar/NegativePauplin/`: independent Challenge, Solution, comparator configuration and v0.4 metadata.
- `checks/verify.py`: independent exact-rational construction of literal cut matrices, inversion checks, positive-weight examples, and bounded enumeration.
- `SELECTION.md`: repository and literature audit, limitations, and parked Coronado investigation.
- `submission/`: reproducible submission archive and manifest.

## Verification

**Lean status: source-reviewed, uncompiled.** No Lean kernel, Comparator, NanoDa, or axiom audit was run. No external Palomar submission has occurred. The canonical proofs and Solution have no intentional holes or custom axioms; the Challenge deliberately leaves proof goals open.

`python3 checks/verify.py` passes exact cut-matrix checks for `3 <= n <= 14` and 144 arbitrary-right-hand-side reconstructions. It also checks all seven four-taxon bases and all 252 five-taxon bases containing all singletons and five pair splits: 162 are independent, 12 nonnegative, exactly the 12 full circular systems. Those finite computations are supplementary; the all-n theorem is proved algebraically.

Prepared at the direction of The-Anh Vu-Le, with AI-assisted mathematics, source review and drafting. No human endorsement or certified publication-priority claim is made. License: Apache-2.0, as in the repository.

### Reproduce the prepared checks

```sh
python3 checks/verify.py
python3 lean/scripts/sync_interfaces.py --check
python3 submission/build.py --check
```

The first two checks passed during preparation. The last checks archive reproducibility and its manifest. The pinned project and its enforcing audit are ready for a later Lean/Palomar run:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

These Lean commands have **not** been run. The 36 comparator targets include the literal pair enumeration, proper/distinct split representatives, actual matrix independence, source right-inverse coefficient formula, and the density obstruction on literal simple-pair cuts. `lean/scripts/targets.json` is the complete paper-to-interface map.
