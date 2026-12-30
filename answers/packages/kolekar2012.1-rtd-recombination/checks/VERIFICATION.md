# Verification record

## Mathematical scope

The [source convention](../docs/SOURCE_AUDIT.md) specifies greedy non-overlapping occurrences, gaps excluding the matched letters and zero features for an empty gap list. The [paper](../docs/paper.pdf) and [formalization map](../docs/FORMALIZATION.md) distinguish full-string collisions, local signal assumptions and statistical guarantees.

* Raw occurrences can overlap. Prefix acceptance agrees with the complete greedy sequence up to the last completed match. A suffix starts a fresh greedy phase. The distinction matters for a repeated letter.
* The positive returns of C recover the A run multiset. The number of zero returns recovers the length of the separators even with no A runs. Mixed words recover endpoint deletions when the word bound permits them.
* The parents and splice have a common literal cut and differ as strings. For a general binary history the tiles occupy the same coordinates in both parents. The short windows have zero features for every word except C. Shifted windows give a positive contrast for the repeated C word at the selected length, including the original square root transform.
* For nonnegative penalties the minimum over every predecessor allows the staying label. A strictly better switching candidate must have a different label. The margin hypotheses compare the full path with every alternative. A missing jump costs mismatches in a disjoint neighbourhood. The nearest correctly labelled slots bracket the matched jump and bound total displacement.
* Ranks count ties at or above the test score. The finite-space validity argument requires exchangeability of whole-string scores, regardless of dependence inside each string. Confidence set projections use a charge strictly above the regret cutoff, so a violating path cannot meet the threshold.
* The error budget result counts incorrect slots. The detection lower bound uses a common observation compatible with a pure history and a changing history. The location lower bound uses a common observation with possible jumps separated by twice the budget.

## Executable checks

[verify.py](verify.py) compares the gap formulas with independent regular expression substitution. It checks the fixed-separator fibres, the literal splice, the phase reset, prefix and suffix moments, exact rational discrepancies and floating standard deviation scores.

[verify_local.py](verify_local.py) enumerates short histories and literal panels. It tests the unknown-separator characterization in both directions and compares encoded strings with independent run concatenation. It checks the template coordinates at fixed word lengths, feature separation, gain, the penalty tie and the upper rank against pure calibration strings. Enumeration of loss matrices compares the optimized path and every tested projected label pair against the full objective. Separate checks exercise dense and separated changes, shifted boundaries, tied calibration scores, feasibility of call histories, the complete set of locations per jump and the sharpness examples.

## Proof checks

[Audit.lean](../lean/scripts/Audit.lean) imports the proof bodies of the library and Solution. Its transitive axiom check permits only `propext`, `Classical.choice` and `Quot.sound`. The independent Challenge imports definition modules with intentional proof placeholders. Comparator checks the Solution against those statements with Lean, verified Con-Ron and NanoDa.

The [route check](check_routes.py) compares the paper's numbered proof dependencies with those traced through lower-level Lean lemmas. It checks the statement tables and the source labels. Complexity estimates, Python code, numerical rounding and the biological interpretation of fitted labels lie outside the kernel proofs. The tests use synthetic finite strings.
