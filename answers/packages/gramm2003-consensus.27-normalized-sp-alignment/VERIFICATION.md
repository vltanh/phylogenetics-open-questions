# Verification record

## Executed

- Independent full uncompressed dynamic programming versus the weighted band solver on **784** multisets of **2–5** binary strings of length at most **2**.
- **3,851** budget decisions, checking infeasibility, exact optimum, source erasure, actual alignment score, and absence of all-gap columns.
- Four additional multiplicity examples, through **1,000** identical copies plus one different word, with normalized budget **1**.
- A second independently written checker validates **7,290** arbitrary padded-row matrices by class-by-class synchronization, and separately repeats **784** full-original/weighted optimum comparisons and **3,851** band decisions. It does not import the solver.
- Static copied-definition, target-signature, and complete proof-source replay synchronization for **35** targets.
- Admission scan for proof libraries and Solution; intentional holes occur only in Challenge.
- Official `formalization.yaml` **v0.4** schema validation.
- Manuscript PDF rendering and visual review; deterministic archive member and SHA-256 verification.

Exact finite checks are regression evidence for the implementation and transcription. They do not prove the unrestricted theorem.

## Formal scope

`normalized_original_decision` states actual end-to-end correctness: the concrete budget-capped, banded mask-lattice recurrence accepts if and only if **all original string copies** admit an SP-Hamming alignment within budget. `OriginalFeasible` allows each duplicate copy its own independent padded row. Literal input indexing, gap erasure, duplicate synchronization, source preservation, weighted expansion, row/column objective equality, all-gap deletion, every-prefix drift, and both directions of the column/path conversion are included.

`normalized_original_threshold` (also `normalized_original_value`) proves that a single table built for budget `K` is correct at every threshold `k ≤ K`. `normalized_original_optimal_value` states directly that an accepted value is feasible for the unrestricted original problem and is no larger than any feasible original budget.

`original_class_count` derives the `q ≤ 2B+1` bound for distinct actual input words on a yes-instance. The sharp class-mass inequality, its single-heavy-class equality case, and the odd-size arithmetic attaining the final class bound are also provided. The exact state-count arithmetic and parameterized operation-count bound have targets.

The paper's machine-operation and bit-complexity discussion is not a formal operational-cost semantics, and the Python program is not extracted or proved as a refinement of Lean code. The stated dynamic-programming bound computes a compressed witness; explicit expansion to an `m × L` padded alignment adds `O(mL)` output time. Duplicate detection/sorting is ordinary input preprocessing; permutation invariance of the SP row objective is proved. Empty strings and trivial single-class inputs are handled by the supplied program and mathematical argument.

## Pinned Lean verification

The `NormalizedSP` and `Palomar` libraries build under Lean 4.37.0-rc1 and
Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The canonical and Solution
axiom audits each cover all 35 targets and use only `propext`, `Classical.choice`
and `Quot.sound`. Lake Comparator accepted the full Solution replay against
the independent Challenge using the default Lean kernel.

The local run disabled unavailable NanoDa in a scratch configuration.
The distributed configuration retains NanoDa. The original proof-library
signatures remain intact. The independent Challenge keeps synchronization
variables local to their declarations so target universe parameters match
the replay. The archive is available for external review.

## Independent review

The coordinating agent independently derived the duplicate synchronization, sharp weight inequality, prefix band and state count, and wrote a separate checker. A second research agent implemented and reviewed the literal padded-row/column bridge. Source review corrected the integer-cast argument, Boolean step case split, a conjunction destructuring issue in prefix conversion, and the dependent `ofFn` representative-list transport. The main theorem was reviewed for accidental assumptions of synchronization, bandedness, or representation equivalence; none remains in its hypotheses.
