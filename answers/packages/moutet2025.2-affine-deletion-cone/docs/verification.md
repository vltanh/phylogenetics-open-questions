# Verification and statement alignment

## Verification status

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Completed checks:

| Check | Outcome |
| --- | --- |
| Independent exact finite certificate checker | 92,610 comparisons passed |
| Independent weighted local fork identities | 256 passed |
| Demonstration solver | β=1/2, 1, 2 gave expected failure, tie, strict-optimal examples |
| Definition/target/wrapper static synchronization | 22 independent targets matched |
| Library and Solution source scan | no sorry, admit, added axiom, unsafe or native_decide |
| Challenge holes | 22 intentional theorem holes; definitions complete |
| Metadata | official formalization.yaml v0.4 schema |
| Manuscript | LaTeX build and rendered-page review |
| Archive | deterministic ZIP, source-byte checks, per-file hashes |

The independent checker was written by another research agent and uses a direct
bitset scan without importing checks/solver.py. It enumerates every feasible
internal extension for all three-column, four-leaf patterns without empty
columns on one seven-vertex binary tree, using ten rational weight assignments.
These are finite checks, not exhaustive checks over arbitrary tree sizes.

## Exact model

Rows are functions Fin m → Bool. Included C A means coordinatewise containment.
Feasible says child rows are contained in parent rows, and FitsLeaves fixes
vertices without outgoing edges.

The events function counts lost runs from the actual three-symbol scan. The
absent symbol preserves the scan flag and therefore does not split an event.
The lostLength function counts actual parent-present, child-absent positions.
The length_is_deleted_residues theorem identifies that count with size P − size C
under feasibility.
The source's optional all-one boundary sentinels can be retained; they contribute
no losses and do not change event counts. Three-column witnesses count the
original columns, or five columns including both sentinels.

The finite graph model admits more than trees. Its sufficient statements
therefore directly specialize to rooted trees; the common-cost declarations
require incoming degree at most one and internal outgoing degree at least d.
The sharpness construction explicitly supplies the source/destination maps,
observed leaf rows, feasibility, earliest completion, required degrees and cost
comparison. It is not merely an algebraic inequality between abstract charges.

## Paper-to-Lean correspondence

| Paper | Declarations | Proof correspondence |
| --- | --- | --- |
| Lemma 2.1 | step_bound, runs_change_bound, events_nested | Exhaust six permitted symbol changes and four flag pairs; induct over columns; identify the charge with erased child residues. |
| Theorem 3.1, exact gap | size_difference, incidence_identity, cost_decomposition, cost_gap | Sum edge differences, group vertex incidences and retain nonnegative event slack. |
| Theorem 3.1, canonical interpretation | canonical_feasible, canonical_at_leaf, canonical_below, canonical_root_fixed | Leaf reachability gives the least feasible extension and fixes the full root row. |
| Theorem 3.1, optimality and uniqueness | canonical_optimal, canonical_unique_with_fixed | Every nonfixed row contributes a nonnegative or strictly positive surplus term. |
| Corollary 3.2 | exact_optimizer_criterion | A finite sum of nonnegative contributions is zero exactly when each term is zero. |
| Lemma 4.1 | fork_canonical, realized_fork_gap, realized_fork_counterexample | Mixed 100/001 leaves force middle row 101; outside 111 leaves force the root; replacing middle by 111 gives the gap. |
| Theorem 1.1, sufficient directions | uniform_coefficient_bound, common_cost_optimal, common_cost_unique | Minimum branching degree gives the lower bound (d−1)β−α. |
| Theorem 1.1, necessary directions | threshold_degree, common_threshold_failure, common_threshold_tie | The actual d-branching fork is cheaper below threshold and ties with a different row at equality. |

The common-cost “if and only if” is presented as sufficient and witness
declarations. It is not hidden in a definition of the desired optimum. The
paper combines those directions in Theorem 1.1.

The general edge-dependent uniqueness statement uses canonical_root_fixed and
canonical_unique_with_fixed, allowing the root coefficient to be zero.
It does not demand strict positivity at a root fixed by observations.
The α=β=0 case remains optimal with no universal uniqueness.

## Challenge independence

Challenge.lean imports only Mathlib. It copies Defs.lean exactly and states 22
targets with intentional holes. Solution.lean imports the proof library,
repeats the same targets and invokes their proofs. The generation script compares
whole generated files; changing a library statement without regenerating the
independent Challenge causes --check to fail.

The Comparator configuration restricts future checking to Lean's standard
axioms propext, Classical.choice and Quot.sound. Actual transitive axiom
dependencies have not been measured, so the metadata does not falsely report
an empty or already-verified axiom list.

## Scope boundaries

The paper's numbered mathematical results and their proof scripts use the same
objects and arguments. The usual interpretation of a finite rooted tree as a
finite edge system is mathematical background rather than a separate imported
tree-library theorem. The explicit fork has depth two, one root, and each other
vertex has one parent by its definitions.

The O(Nm) algorithm analysis is proved in prose by counting postorder OR and edge
scan operations. Python executable refinement, recursion/resource bounds and
bit complexity are not Lean targets. The theorem is over real nonnegative
weights; the exact checker and demonstrations use rational arithmetic.

There is no claim that all affine deletion-only optimization is solved, that the
source's complete all-optima graph construction extends outside the cone, or that
mixed insertion–deletion asymmetric costs have been settled.
