# Original question, scope and executed verification

Review date: December 1, 2026. The additive simultaneous comparison and the
positive-gap extension remain **Claimed**. Formal checking does not turn
an unpublished solution into a published literature answer.

## Literal source and model

[Hein (1990)](https://doi.org/10.1016/0076-6879(90)83041-7), p. 644,
proposes comparing more than two graphs simultaneously by the analogue of
three-sequence comparison. Page 628 explicitly introduces single-letter
indels and substitutions with unit cost. Equations 2–4 describe the
between-string operation for two sequence sets. The present local star
objective minimizes the sum of unit edit distances to one chosen path in
each input language. At k=2 the triangle inequality and an attaining
closest endpoint pair identify the same between strings; at k>=3 the
shared center gives the simultaneous local comparison requested in that
introductory model. It supplies both the optimum and a graph for all
optimal centers, rather than committing to one arbitrary center.
Original source PDF SHA-256:
`3d1539aba00fca89da466a79234338571d5e38737547250b4603f037f257aed7`.

Inputs are finite nonempty acyclic letter languages, with k>=1. Topological
ranks are explicit hypotheses of the rank/loop results; feasibility is
explicit in the attained-cost target. They are properties of the stated
inputs, not assumptions of the desired answer. Silent edges and sets of
edge labels have the usual finite closure/parallel-letter normalization
explained in the paper. The finite output and time bound concern those
normalized letter DAGs. Empty words and multiple accepting states are
allowed. The result does not assert improvement on every empirical data
set, solve the global progressive-tree optimization problem, or implement
Hein’s later affine-gap extension.

## Prior results and separate extension

[Han, Ko, Ng and Salomaa (2017)](https://doi.org/10.1007/978-3-319-53733-7_14),
Definition 3, constrain each language’s distance by one common radius;
Theorem 14 proves fixed-k tractability using weighted product automata.
The primary accepted manuscript was read from the
[Liverpool repository](https://livrepository.liverpool.ac.uk/3007016/).
The journal extension appeared in 2021, doi:10.1016/j.ic.2020.104615.
These are minimax rather than additive-language results. Their product
construction is credited background, not evidence that the precise
additive objective and output language were already resolved.

[Nicolas and Rivals (2005)](https://doi.org/10.1016/j.jda.2004.08.015)
already establish binary singleton median hardness; their author’s
[publication account](https://www.lirmm.fr/~rivals/publication/nicolas-jda-2005/)
was checked. [Wehar, Proposition 4](https://michaelwehar.com/documents/TreeShaped.pdf)
explicitly builds one binary tree-shaped clause automaton per 3-SAT clause.
That primary proof establishes the prior zero-score feasibility mechanism.
The current clause graph instead records one satisfaction bit per layer.
Its exact distance is each assignment’s violation bit, and replication
plus two opposing unit clauses yields a positive optimum with an arbitrary
constant gap. These stronger cost identities and all-minimizer statements
are the claimed extension. They are not presented as the first automata
intersection reduction or the first median-string hardness result.

Screening covered Hein’s source, multiple-language consensus/median
algorithms, weighted automata and restricted intersection reductions.
The inspected later deferred-path descriptions still perform pairwise
combinations. No complete published additive-language answer or exact
width-two positive-gap statement was located in this bounded search.
The imported question map assigns hein1990.1 to this package/PR 546 only;
raw and canonical copies are provenance copies, not independent answers.
The hein1990.2 detour package concerns the other p. 644 proposal.

## Original targets and proof route

Every original Lean file, all 27 public/private theorem/lemma signatures,
shared definitions, Challenge, Solution and Comparator configuration are
byte-identical to the immutable imported PR. Their hashes are retained in
`checks/signature-fidelity.json`. No theorem was repaired by modifying its
model or statement. The manuscript’s alignment splitting and synchronization,
positive all-stay deletion, topological rank, clause-bit induction,
one-substitution repair and padding arguments are the original proof routes.

| Manuscript | Configured targets |
|---|---|
| Theorem 1, synchronized attained costs | blocks_iff, joint_iff, joint_minimum |
| Theorem 2, acyclic optimal-center representation | progress_rank, optimal_reduced |
| Theorem 3, exact assignment costs and all minima | clause_graph, clause_distance, score_assignment, wrong_length, optimum_iff, zero_iff |
| Theorem 4, positive padding cost | positive_gap |

For the hardness construction all clauses have a common positive length
and contain a satisfiable literal; tautologies and duplicate clauses are
allowed. `nonemptyClause` states this concrete literal property. The
nonempty formula condition in the all-minimizer theorem is necessary:
it excludes wrong-length zero centers of the empty formula. Opposite unit
clauses make the padded formula nonempty even when its original part is
empty. The parameter n in `positive_gap` encodes n+1 variables, as its
original statement explicitly says.

## Formal boundary

The formal core proves edit/block/path equivalence, attained joint costs,
rank progress and removal of all-stay emissions, concrete clause acceptance,
exact violation costs, all optimizing assignments and replicated assignment
costs. It does not directly construct and prove the reverse-topological
shortest-path output procedure, count its states/operations, formalize the
epsilon-elimination normalization or prove the k=2 metric interpretation.
Those are manuscript arguments built on the formal structural results.
Likewise 3-SAT hardness, NP membership, counting complexity and the
polynomial-time approximation contradiction use classical complexity
facts in the paper rather than a formal Turing-machine reduction. Python
implements the described finite DAG construction; its refinement to Lean
is not proved. These are explicit coverage limits, without any hidden
formal axiom or assumption of the desired algorithmic conclusion.

## Executed checks

Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
are unchanged. The full pinned build and all 12 exact-target axiom checks
pass. Comparator validates the unchanged target types using con-ron
(2,919 exported declarations), NanoDa and Lean default kernels. The
existing enforcing `import all` audit checks 177 library/Solution
declarations, including private/generated helpers, allowing only
`propext`, `Classical.choice` and `Quot.sound`. The 12 intentional
Challenge holes are excluded. Actual evidence hashes are recorded in
`checks/kernel-verification.json`.

`checks/verify.py` independently enumerates 84 graph tuples with up to
three inputs, compares the entire optimal-center language and its cost
against a string-edit oracle, and verifies 155 two-variable clause-graph
instances against truth tables. These finite examples corroborate the
implementation; the universal structural result is the proof. Static
checks verify shared definitions, all 12 Challenge/Solution signatures,
immutable original source hashes, admission exclusion, exact pins and the
official v0.4 metadata schema. The deterministic archive checker verifies
every payload byte, SHA-256 and CRC. No external registry acceptance or
human peer review is represented.
