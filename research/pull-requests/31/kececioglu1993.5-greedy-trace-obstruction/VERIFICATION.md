# Verification record

Status: **manually reviewed mathematical and Lean draft; not compiled**.

## Completed

- Checked the primary-source input promise, immediate-precedence definition,
  component restriction, and description of the greedy choice.
- Independently checked the optimum and the forced-choice proof, including
  `n=0`, every anchor combination, and termination.
- Ran `checks/source_scc_audit.py`: all 24 guarded/unguarded instances for
  `n=1,…,12` passed exact optimality and all greedy tie-outcome checks.
- Prepared identical independent Challenge/Solution theorem headers and a
  verbatim definitions copy. `lean/scripts/check_source.py` checks these bytes
  and rejects implementation proof holes or extra axioms.
- Pinned Lean, Mathlib, and transitive dependency revisions.

## Pending

- Lean parsing, elaboration, compilation, and kernel checking.
- Executed axiom audit.
- Comparator and independent-kernel runs.
- Human mathematical/source/novelty review.

No Palomar submission has been made. The metadata's zero implementation-hole
count describes source text, not successful kernel verification. The independent
Challenge deliberately contains twelve theorem placeholders.

## Review finding that changed the result

The first proposed pairwise family was invalid as an answer to the original
source-restricted heuristic. The source restriction avoids the proposed bad
run. This was corrected before publication: the final family adds guards and
explicitly restricts its claim to general alignment graphs. The original
promised question remains open in this package.
