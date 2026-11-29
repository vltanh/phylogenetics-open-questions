# Hardness questions: selection and research record

Prepared November 29, 2026. The supplied `random-notes` repository reference
resolves to this repository; the active catalogue is [questions.tsv](questions.tsv).

## Priorities and outcomes

| Priority | Question | Reason for choosing it | Outcome |
| --- | --- | --- | --- |
| 1 | **dcm2.2 (1999)**, also **wu2008.2 (2009)** | Old, central algorithmic question; a bounded-degree classification would rule in or rule out a broad refinement strategy. | Exact all-budget reduction verified. Degree-four refinement is NP-complete by standard MAX-2-SAT hardness, even with balanced binary characters within Hamming distance four of a common background. |
| 2 | **ng2000.2 (2000)** | Old question with a precise frequency restriction and a tractable exact tree construction. | Verified partial answer: polynomial padding preserves hardness for any fixed positive-power frequency bound on one reference. The logarithmic-to-positive-power gap remains open. |
| 3 | **chindelevitch2006.1 (2006)** | Long-standing binary-tree unit-cost hardness question with practical ancestral-reconstruction relevance. | Parked after identifying the obstruction to the natural star-to-binary reduction. No hardness result claimed. |
| Pivot | **docker2026.3 (2026)** | A recent question whose exact reversal condition admits a short structural reduction and a stronger all-budget characterization. | Verified exact-q reduction on subdivisions of cubic graphs, with a stronger scaling theorem for every at-most reversal budget. |

Three agents investigated different problems concurrently. The indel thread
pivoted when its natural reduction failed to preserve the stated model. The
completed work has one primary directory per problem; the two parsimony
catalogue entries share one directory because they ask the same degree-bound
question.

## Completed packages

### Degree-four parsimony refinement

Directory: [dcm2.2-bounded-degree-parsimony](dcm2.2-bounded-degree-parsimony/).

The input has `4n+2` distinct taxa, `7n+2` unrooted vertices, and exactly `n`
degree-four vertices along one path. The topology depends only on the number
of variables. Lean proves that every legal binary refinement is represented,
that its Fitch score equals the minimum over actual ancestral assignments,
and that its total score is the explicit baseline plus its unsatisfied-clause
count. Completing neutral choices preserves every excess budget.

The character count and alphabet alone do not explain the hardness: the
alphabet is binary, every character is balanced, and the general distance
formula gives a common Hamming ball of radius four for MAX-2-SAT. Baseline
attainment instead uses 3-SAT and radius six. No multiplicative approximation
ratio is inferred from the additive offset.

Validation: complete Lake build, all 736 declarations audited for standard
axioms, six independent Challenge/Solution statements compiled, exact copied
definitions checked, metadata schema checked, and 91 independent exhaustive
ancestral-state cases passed. The six-page PDF was rendered and inspected.

Sources include the [DCM2 paper](https://cdn.aaai.org/ISMB/1999/ISMB99-015.pdf),
[Wu–Moulton–Steel](https://pubmed.ncbi.nlm.nih.gov/19179705/), and
[Garey–Johnson–Stockmeyer](https://doi.org/10.1016/0304-3975(76)90059-1).
The manuscript records the conflicting solved marker in
[Steel's July 2018 list](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/conjectures_updated.pdf).
The mathematical reduction is verified; publication priority still needs
human literature review.

### Sparse reference occurrences in bi-rooted quartets

Directory: [ng2000.2-sparse-birooted-quartets](ng2000.2-sparse-birooted-quartets/).

The padding adds `p` fresh cherries with constraints `xa | b_i c_i`.
Compatibility is preserved in both directions for actual binary trees.
The number of occurrences of the other reference `y` stays unchanged, while
the output has `n+2p` active taxa and `m+p` quartet records. Taking `p=r^d`
gives `r^d <= n'` with polynomial size for each fixed `d`.

This is an elementary consequence of the published hardness theorem.
The same [2000 source paper](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/two-root.pdf)
already provides the `5^k` enumeration underlying the logarithmic-frequency
polynomial regime. The new package supplies exact formal tree semantics and
promises, not a full frequency dichotomy. It preserves connectedness of the
ordinary-label incidence graph when present; it does not claim a separate
connected-input hardness theorem without a corresponding source restriction.

Validation: complete Lake build, all 294 library/Solution declarations audited,
independent definitions checked, and exhaustive adjacency-tree/path checks
covering all source-quartet truth profiles on the tested leaf sets. The
five-page PDF was rendered and inspected.

### Robust st-orientations under exact reversal budgets

Directory: [docker2026.3-robust-orientations](docker2026.3-robust-orientations/).

Replace each edge by a path of length `q`. Every st-orientation of the
subdivision is forced to orient each path coherently, because each new vertex
has degree two and is neither the designated source nor the designated sink.
Lean proves that an orientation safe under exactly `q` reversals exists in
the subdivision if and only if a one-reversal-safe st-orientation exists in
the original graph. The established cubic-graph hardness theorem in
[Döcker–Linz](https://arxiv.org/abs/2608.28654) therefore gives NP-completeness
for each fixed `q >= 2`, even on subdivisions of cubic graphs.

The stronger theorem says that a coherent lift with path length `ell` is
safe under at most `K` reversals exactly when the original orientation is
safe under at most `floor(K/ell)`. The literal exactly-q case is proved
separately; exact and bounded reversal safety differ in general.

The formalization includes rational ranks equivalent to finite-graph
acyclicity, arbitrary target-orientation coherence, designated source/sink
preservation, simplicity, and exact vertex and edge counts. The degree-three
consequence follows directly from the verified incidence descriptions; no
separate numeric degree predicate or theory of NP is claimed as formalized.

Validation: all proof modules and eight independent Challenge/Solution
statements compiled, all 142 library/Solution declarations passed the axiom
audit, copied definitions and metadata checked, and 1,892 independent
reversal-budget comparisons plus 108 bipolar orientations checked. The
manuscript PDF was rendered and inspected.

## Parked: binary unit-cost indel parsimony

The [2006 paper](https://doi.org/10.1142/S0219720006002168) establishes
unbounded-degree hardness. The later primary paper by Moutet, Rivals and
Pardi, [Algorithms to reconstruct past indels: The deletion-only parsimony
problem](https://doi.org/10.1371/journal.pcbi.1012585) (2025), still reports
the binary-tree complexity as unknown.

Replacing a hard star instance by a binary resolution introduces internal
branches on which one event can affect several leaves. The star objective
therefore ceases to decompose in the required way. Large branch-dependent
penalties could forbid these events, but would change the unit-cost model.
No state-forcing invariant repairing that reduction was established. A next
attempt needs such an invariant, a different binary-tree gadget, or an
algorithm exploiting the unit-cost structure. The catalogue status remains
open; this obstruction is a research note, not a formal impossibility theorem.

## Verification and submission boundary

Each completed directory includes a paper source/PDF, Lean project, independent
Challenge and Solution, comparator configuration, formalization metadata, and
reproduction scripts following the reference project layout.

The Lean packages prove the new finite reductions and their stated promises.
Classical source NP-completeness and the conventional encoding/certificate
runtime arguments are explicitly external to Lean. No source hardness is
smuggled into a new axiom.

The normal Palomar comparator was blocked before comparison for the parsimony
and quartet projects by `bwrap: loopback: Failed to create NETLINK_ROUTE socket:
Operation not permitted`. The orientation project's clean-copy attempt stopped
earlier, while fetching the pinned Mathlib dependency, because `github.com`
could not be resolved in that execution context. No sandbox relaxation was
used. The manuscripts and package READMEs record that comparator/NanoDa
acceptance must be rerun on a compatible host. No Palomar submission or
independent human endorsement has been made.
