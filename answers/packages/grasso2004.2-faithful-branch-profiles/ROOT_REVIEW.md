# Coordinating-agent review

## Source scope

The reviewer independently read Grasso and Lee (2004), DOI
10.1093/bioinformatics/bth126. The full PO-MSA representation retains source
sequence identities, and recombination is intentional in the original method.
The result therefore concerns a local-marginal probabilistic replacement that
forgets path linkage, not an assertion that the full PO-MSA has lost its input
or that all recombination is an error. Markov factorization, residual-state
minimization, and likelihood-ratio calibration have established antecedents.

## Independent implementation audit

The coordinating agent independently enumerated every nonempty subset of the
binary path ensembles for one, two, and three diamonds, with both unit and
unequal positive integer weights. Across **546 ensembles and 4,212 path
probability comparisons**, the repaired generator reproduced the empirical law
exactly. The fidelity diagnostic agreed with direct equality of the local model
and the empirical distribution. Its state count equalled an independently
constructed set of normalized full-suffix residual tables.

Source review found two implementation scaling issues in the first draft:
full prefix tuples at every trie node, and recursion in distinguishing-witness
construction. Both were replaced with parent pointers and iterative traversal.
The scoring implementation has an explicit finite substitution/deletion model;
insertions are outside its scope.

## Formal bridge review

The first proof draft supplied single-merge matrix results and a fixed-length
trie theorem. The reviewer requested an explicit variable-length generator with
stop probabilities and a direct equality to the original weighted path law,
so the formalization would support the constructive repair described in the
paper. The added bridge was reviewed directly. `finitePathLaw` sums the original
weighted records. `canonicalGenerate` has explicit stop probabilities and
normalized-derivative transitions on variable-length lists. The finite-support
and zero-mass arguments justify all branches of its induction, yielding exactly
the original path probability. Direct list-law congruence theorems identify both
transition probabilities and normalized child states. The cardinality theorem
counts distinct normalized continuation rows, with vertex tags retained for the
stated refinement class; it makes no claim about arbitrary hidden-state models.

## Formal and submission status

This is a mathematical/source review, not Lean compilation or kernel checking.
No executed axiom audit, Comparator, NanoDa, or external submission is claimed.
The final package records source synchronization, metadata, rendering, and
archive validation separately. Publication priority and human expert review
remain unverified.

## Independent cross-reviews

One additional agent reviewed the generator and list-law congruence bridge;
another reviewed likelihood-ratio calibration, the concrete deletion/emission
channel, the observation pushforward, and diamond mass formulas. Neither found
a substantive mathematical gap. The review requested explicit rational
probability scope to match Lean and qualified non-identifiability to at least
two diamonds. Numerical mass formulas remain valid for one diamond.

Root also corrected the construction cost to account for arbitrarily many
empty input records: with N records and T=1+sum of their lengths, expected
structural work is O(N+T log T), before rational bit costs. The exact-state
bound remains T; input-inclusive storage is O(N+T).

## Final package review

All five rendered manuscript pages were inspected; the final changed pages
3–5 were rendered and checked again. The README and theorem map were reviewed
for the same rational probability scope and deterministic, vertex-preserving
minimality class as the proof. The 54 Challenge target signatures, copied
definitions, and complete Solution proof replay passed synchronization and
source-admission checks. Dependency pins were checked.

Metadata passed the official formalization.yaml v0.4 schema at
`99c678e569c7c4c0772db297c5ddd5e4c9b6322e` and the current Palomar
`load_formalization_metadata` contract at
`351a8fde2398f75215fc3e4ada37061d0ef4f151`. The standalone archive includes
the license and was rebuilt after these notes. Its exact file payload and
checksums were checked against the final source. These are source and packaging
checks; no Lean, kernel, Comparator, NanoDa, or external submission run occurred.
