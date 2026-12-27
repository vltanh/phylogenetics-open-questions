# Adaptive quadratic disentangling of two phylogenetic trees

**Question:** `matsen2008.3`, the request following Matsen–Mossel–Steel's
Theorem 23/Corollary 25 for an algorithm faster than the stated `O(n^7)` implementation.

The supplied algorithm reconstructs a promised nonempty set of at most two binary
phylogenetic trees with at most **25·binomial(n−2,2)** adaptive queries on at most six
leaves. It uses **O(n²) time and O(n) working space** with an indexed oracle and
cached node representatives. Reading a complete sequential table of all such
restrictions separately costs **Θ(n⁶)**; total time with that input is O(n⁶).

## What changes

Run ordinary rooted-tree leaf insertion using unordered responses. Stop at the
first discordant quartet. If there is none, both trees followed the same correct
single-tree computation and coincide. Otherwise that one quartet labels all
later triple queries through a constant-size bridge; run insertion for each
component. This avoids enumerating all anchored quartets or constructing the
quadratic matching graph on them.

The local bridge is from the original paper. Humphries's 2008 thesis already
uses a separating-set anchor. This package provides an explicit adaptive
implementation and its bounds, with appropriate predecessor credit. The bounded
literature audit does not certify priority.

## Deliverables

- `docs/paper.tex` and `docs/paper.pdf`: mathematical draft, model, algorithm,
  proofs, prior-work audit, exact formal scope.
- `checks/disentangle.py`: exact executable reconstruction with cached
  representatives, promised-input checks, and an independent graph-based test oracle.
- `checks/verify.py`, `checks/results.json`: exhaustive small-pair checks and seeded
  larger examples, including the raw oracle-call bound.
- `lean/PairDisentangling/`: shared definitions and proof-library modules.
- `lean/palomar/PairDisentangling/`: independent Challenge/Solution, Comparator
  configuration, and `formalization.yaml`.
- `checks/VERIFICATION.md`: evidence and precise boundaries.

Run the executable checks from this directory:

```sh
python checks/verify.py
```

All 5,692 unordered pairs for n=3..6, 1,150 seeded pairs for n=7..40, 636 additional
disjoint-quartet alignment cases, and 600 five-leaf determinacy cases pass.

## Formal coverage and status

The pinned Lake build and axiom audit passed. Lean and NanoDa accepted all
15 public targets in Comparator replay. The paper records the earlier source
review. See the [verification ledger](checks/VERIFICATION.md) for the results.

Fifteen targets cover explicit five-leaf determinacy, the three-link seven-leaf
bridge, both phase transports, the bounded adaptive learner reduction, detector
observability, the query budget, actual tree insertion as the inverse of
largest-leaf erasure, the per-insertion path bound, and hierarchy recovery from
rooted triples. The proof library and Solution have no placeholders or added
axioms. Challenge imports the theorem-free definitions rather than the solutions.

The complete algorithm theorem has a mathematical proof and exact executable
validation. The current Lean package does **not** supply an end-to-end program
refinement proof: finite-list orchestration, arbitrary-label relabeling glue,
ordinary restriction composition, the graph-to-`LocalFive` encoding dictionary,
composition of the oriented-query lifting into the complete algorithm, and RAM
operation counts remain explicit background/prose boundaries. The generic Lean
adaptive theorem assumes `run L p₀ = o₀` and `run L p₁ = o₁` as its bounded
single-learner correctness inputs; the separate concrete insertion theorem proves
the nontrivial structural insertion step. The final `25K` target proves budget
arithmetic, not an end-to-end cost semantics for the Python program.

The oracle promise is global consistency with the same one or two trees. The
program detects several malformed local responses but does not certify arbitrary
tables as globally consistent. It infers topology, not branch lengths, mixture
weights, or a finite-sequence statistical error bound.

## Primary sources

- [Matsen–Mossel–Steel (2008)](https://doi.org/10.1007/s11538-007-9293-y),
  Theorem 23, Lemma 24, and p.1129.
- [Humphries (2008), Chapter 6](https://ir.canterbury.ac.nz/server/api/core/bitstreams/2bed26e5-f6ae-41af-a58c-37ffb04da516/content),
  especially Theorem 6.2.8.
- [Sullivant (2012)](https://arxiv.org/abs/1107.2880), bounds on disentangling numbers.
- [Breen-McKay (2021), Chapter 5](https://repository.lib.ncsu.edu/server/api/core/bitstreams/b70a546a-e58a-4f40-ab55-626e38eb5c64/content),
  later set/multiset disentangling results.
