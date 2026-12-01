# Source-format kernel and verification

Review date: December 1, 2026. This is a **Claimed** complete theoretical
certifying preprocessor for complete unweighted MQI. Comparative practical
performance is unmeasured; no empirical superiority is represented.

## Literal source and prior guarantee

Gramm’s [2003 dissertation](https://d-nb.info/973911271/34), Section 6.7,
Question 3 on p. 106, asks for a practically relevant problem-kernel
reduction. The source gives no quantitative benchmark requirement.
Its mathematical problem is complete unweighted MQI: exactly one binary
quartet topology on every four-set, and at most k edits to a binary tree.
Weighted experiments and sparse MQI are separate source questions.
Original PDF SHA-256:
`ca62eb6fd776855b94e19957c006038f14e2b0a47340d6df51e144bb8348f9ab`.

The same primary source, pp. 86/89, credits Berry et al.’s quartet cleaning
with exact solving when k<(n-3)/2. Running that solver and validating its
result in this regime leaves n<=2k+3 in every undecided instance. This is
the prior kernel-size argument. The present result does not claim that
size guarantee as new. The primary Wu–You–Lin (2006) paper was also read:
it gives polynomial exact solving for k<=cn for each fixed constant c,
with a degree depending on c. These are credited algorithmic inputs.

The contribution verifies safe resolution-specific vote domains and an
explicit polynomial kernel procedure. It is complete at the theoretical
level: parameter-bounded original-format output and exact equivalence
are proved. The optional domains are safe for all budgets. Comparative
benchmarks remain a separate unmeasured issue, rather than an additional
theorem that the source specified and this work failed to prove.

## Exact original-format reduction

The vote pass costs O(binomial(n,5)) constant-size lookups and stores
O(binomial(n,4)) counters. Empty domains or too many forced edits reject.
Singleton domains give a candidate, checked against the edit budget and
all quintets. Complete-input five-local compatibility supplies a tree;
Gramm Proposition 6.2.1/Theorem 6.2.4 gives that classical criterion.
If n>=2k+4 yet domains are not all singleton, the uniqueness theorem
rejects. Otherwise the original instance has n<=2k+3 and is returned.

The executable `checks/reduce.mjs` packages the existing vote algorithm’s
decisions as instances of the original MQI problem. YES becomes n=4,
Q=[0],k=0. NO becomes n=5,Q=[0,0,0,0,1],k=0 in lexicographic quartet
order. The latter is one coordinate from the all-zero quintet; the
15-word code has minimum distance 2, so it is incompatible. Undecided
input is returned with the same n,Q,k. Thus yes/no equivalence holds,
output parameter never grows, and the output has at most max(5,2k+3)
taxa and O((k+1)^4) implicit quartet entries. The constant five cannot be
omitted at zero budget. The public adapter uses the original routine’s
n>=4 complete-array input contract; smaller cases are trivial in the
mathematical reduction. Canonical renumbering removes arbitrary labels.

For k>=n-3, the domain test is vacuous: its left side is at most n-3,
while its right side is at least k, so every resolution is retained.
This is a structural limitation, independent of benchmarks. The input
is already bounded by n<=k+3 there, so kernel validity is unaffected.
The rule need not prune every instance, improve the earlier size bound,
or solve the remaining kernel in polynomial time.

## Original model, targets and formal boundary

All seven original theorem signatures, all mathematical definitions,
Challenge and Comparator configuration are preserved. Canonical Main
and standalone Solution are identical and unchanged in this replay.
Earlier integrated proof repairs only use explicit finite-cardinality
rewrites and conditional simplification, following the original route.
The raw imported snapshot is retained. The original JavaScript vote
algorithm is byte-identical; only a source-format adapter and its check
were added. Source hashes are in `checks/signature-fidelity.json`.

The seven targets are local_distance, clean_vote_unique,
contaminating_taxon, contamination_bound, wrong_votes_le,
necessary_vote_bound and unique_domain. They prove the concrete local
code’s recovery property and generic contamination/domain counting.
The latter targets expose a hypothesis hclean saying that uncontaminated
fifth taxa vote for the true resolution. The manuscript supplies it for
the actual votes using tree restrictions and local unique completion;
Lean does not construct a phylogenetic tree and derive that bridge.

The 15-codeword graph realization, complete-input five-local consistency,
BUILD reconstruction, fixed-instance packaging and runtime are manuscript
proofs or explicitly cited facts. The full JavaScript refinement to Lean
is not proved. These boundaries do not replace a mathematical kernel
equivalence gap; the manuscript gives the complete algorithmic proof.
The counts use finite exact integer data; the JavaScript API enforces
safe integer inputs. Weighted or incomplete quartet systems are outside
this package’s model.

## Executed checks

Pins are Lean 4.37.0-rc1 and Mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The full build and all 7
exact-target axiom checks pass. The unchanged Comparator configuration
passes NanoDa and Lean default kernels. Main and Solution declare the
same names, so the enforcing exhaustive audits run in separate
environments; each checks 20 declarations including generated helpers,
allowing only propext, Quot.sound and Classical.choice. This is 20 in
each identical environment, not 40 distinct declarations. Challenge
alone contains 7 intentional placeholders. Actual evidence hashes are
in `checks/kernel-verification.json`.

The original exact checker confirms 15 quintet words with minimum distance 2,
105 six-taxon binary trees, 3,255 zero/one-error decoding cases and 729
five-taxon budget cases. The new adapter check compares 738 source-format
outputs against independent full five-taxon feasibility enumeration,
checks the size/parameter bounds and fixed NO instance, and confirms 243
high-budget full-domain cases. These are finite implementation checks;
the general proof remains the mathematical argument. Static checks
validate all 7 types, shared definitions, original source hashes, exact
pins, admission exclusion and the official v0.4 metadata schema.

The deterministic archive includes the JavaScript vote algorithm,
adapter and both check scripts, as well as Lean, manuscript/PDF, schema
and receipts. Every byte, SHA-256 and CRC is checked. No human peer review,
original-author endorsement or external registry acceptance is claimed.
