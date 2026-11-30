# A sharp affine-cost region for earliest deletion reconstruction

**Question:** moutet2025.2, affine deletion costs in Moutet, Rivals and Pardi,
[Algorithms to reconstruct past indels: The deletion-only parsimony problem](https://doi.org/10.1371/journal.pcbi.1012585),
Section 8. **Status:** a sharp parameter-region result; the general question remains open.

The earliest deletion reconstruction retains a residue at an ancestral vertex
exactly when an observed descendant leaf retains it. This directory characterizes
when that reconstruction is optimal for every input under the affine event cost
α + βℓ, where ℓ counts actual deleted residues.

For all rooted trees of minimum internal outdegree d ≥ 2, the reconstruction is:

- universally optimal **if and only if (d − 1)β ≥ α**;
- the unique optimal ancestral alignment for every input **if and only if
  (d − 1)β > α**.

For binary trees the threshold is β = α. Three alignment columns suffice to
disprove universal optimality below the threshold and universal uniqueness at
equality. Zero penalties are included: when α = β = 0, all feasible alignments tie.
Uniqueness concerns ancestral rows, not an ordering of deletion events.

The [paper](docs/paper.pdf) and [Lean project](lean/) contain the same event-scan,
incidence-certificate and actual-tree witness arguments. The Lean scripts were
reviewed at source level and contain no admitted proofs outside intentional
Challenge placeholders. **They have not been compiled or kernel checked.**
Comparator, NanoDa and the axiom audit have not been run; elaboration errors may
remain. This is a submission-ready draft package, not a certified formal result.

## Edge-dependent costs and all optimal alignments

Let edge e have nonnegative opening and extension penalties α_e, β_e. For each
nonroot internal vertex v, put

    η_v = Σ_(e out of v) β_e − β_in(v) − α_in(v).

The earliest deletion reconstruction C is optimal whenever every such η_v is
nonnegative, and its ancestral rows are unique if all are positive. More
precisely, for any feasible extension A,

    cost(A) − cost(C) = Σ_v η_v s_v + Σ_e α_e r_e,

where s_v = |A_v \ C_v| and r_e = D_e(A) + s_child(e) − D_e(C) ≥ 0.
The root coefficient is the sum of its outgoing extension penalties; leaf and
root surpluses are zero. Thus the formula also characterizes **all** optimal
alignments in the region: every individual term on the right must vanish. A local
three-column fork makes each vertex inequality sharp. We do not assert a
necessity characterization for every individually fixed edge-weighted tree.

The event inequality is proved from the actual three-symbol scan.
Parent-absent columns are skipped before counting lost runs. Counting ordinary
consecutive alignment gaps would describe a different objective.

## Practical algorithm

[checks/solver.py](checks/solver.py) constructs C by a postorder OR, evaluates
its affine cost and checks the cone. It uses O(Nm) arithmetic operations for N
vertices and m columns. The compare function returns the exact cost-gap
decomposition against another feasible extension. Use Python Fraction values
for exact rational penalties.

Outside the cone, solve returns the candidate with certified_optimal=False.
This does not mean the candidate fails on that particular input; the universal
guarantee no longer follows. This package does not solve general affine
optimization below the threshold or asymmetric insertion–deletion optimization.
The runtime analysis is a mathematical argument; the Python implementation and
its complexity have not been formally refined in Lean.

~~~sh
python3 checks/solver.py
python3 checks/independent_review.py
python3 lean/scripts/sync_targets.py --check
~~~

The independent checker passed **92,610 exact certificate comparisons** and
**256 weighted fork identities**. It directly scans parent-filtered sequences
and does not call the solver. Finite checks support, but do not replace, the proof.

## Manuscript and formal correspondence

| Manuscript result | Main Lean declarations |
| --- | --- |
| Lemma 2.1: actual event inequality | step_bound, runs_change_bound, events_nested |
| Theorem 3.1: exact gap and edge cone | cost_decomposition, cost_gap, canonical_optimal, canonical_root_fixed, canonical_unique_with_fixed |
| Corollary 3.2: every optimum | exact_optimizer_criterion |
| Lemma 4.1: actual observed-tree obstruction | fork_canonical, realized_fork_gap, realized_fork_counterexample |
| Theorem 1.1: universal sharp threshold | common_cost_optimal, common_cost_unique, threshold_degree, common_threshold_failure, common_threshold_tie |

The Challenge imports only Mathlib and copies the definitions exactly. Its 22
theorem statements are independently stated; the Solution repeats those
signatures and invokes the library proofs. The static synchronizer checks the
copied definitions, signatures, wrappers, configuration and absence of added
axioms or admitted proof commands. See [verification](docs/verification.md).

## Layout and submission

The layout follows fischer2025-perfect.3-fixing-taxon-extremum:

- docs/paper.tex and docs/paper.pdf: draft manuscript.
- docs/research-log.md: problem selection, prior-work screening and remaining questions.
- docs/verification.md: verification record and formal scope.
- lean/AffineDeletion/Defs.lean: alignment, event and witness definitions.
- lean/AffineDeletion/Main.lean: scan bound, exact decomposition and sufficient region.
- lean/AffineDeletion/Fork.lean: leaf-observed tree witnesses and sharpness.
- lean/palomar/AffineDeletion/: Challenge, Solution, Comparator configuration and metadata.
- checks/: exact algorithm, independent finite checks and deterministic archive builder.
- submission.zip, submission-manifest.json and submission.zip.sha256: reviewable package.

See [SUBMISSION.md](SUBMISSION.md) for commands, paths and remaining formal checks.
The package has not been submitted to Palomar.

## Prior work and credit

The contribution is this exact universal parameter characterization and its
edge-dependent certificate. Unit-cost deletion-only algorithms are due to
[Moutet et al. (2025)](https://doi.org/10.1371/journal.pcbi.1012585).
[Chindelevitch et al. (2006)](https://doi.org/10.1142/S0219720006002168) introduced
the indel-parsimony model and already gave polynomial insertion-only results for
arbitrary costs. [indelMaP (2024)](https://doi.org/10.1093/molbev/msae109) already
uses affine penalties in applied ancestral reconstruction.

The-Anh Vu-Le directed the work. OpenAI Codex agents developed the argument,
source-reviewed the Lean draft, wrote the implementation and manuscript, and
independently checked the finite instances. No human line-by-line review or
source-author endorsement is claimed. License: Apache-2.0.
