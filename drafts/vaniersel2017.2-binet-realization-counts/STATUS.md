# Research checkpoint

**Original question:** `vaniersel2017.2`, count all binary level-1 networks realizing a dense compatible binet collection.

**Disposition:** partial; recorded and stopped at the throughput cutoff. Do not mark this question solved.

## Completed work

1. Primary-source and repository screening found no earlier repository attempt at this specific question. Unconditional level-1 enumeration is known and is used as background.
2. Explicit structural maps and inverse proofs for parallel and serial decompositions, actual relation components and signatures, no-cut lemmas, actual fresh-leaf insertion and recovery, and a decorated-bracketing root recurrence.
3. A Python candidate counter, recognizer and sampler, independent grammar enumeration through five taxa, and an independently developed explicit-DAG restriction check through four taxa.
4. A structural paper and matching source targets, a separate proposed-results manuscript, and Palomar packaging restricted to the completed structural source statements.

## Exact unresolved gates

1. **Global fibre transport.** Establish the bijection between all canonical `Net.Valid` objects with one prescribed signature and independently valid decorations of its canonical series-parallel factors. The structural inverse maps retain all raw information, but the factor-by-factor prescribed-signature transport is not finished.
2. **Canonical assembly surjectivity.** Show that every canonical labelled tree and every canonical unordered forest pair has the required unique largest-leaf deletion predecessor. The source already proves actual slot counts, insertion closure and joint injectivity; these are insufficient for total family cardinalities.
3. **Composition.** Combine those two results with the finite bracketing recurrence to justify the candidate global count, uniqueness rule and uniformity of the full network sampler.
4. **Lean elaboration.** No compiler, kernel, comparator or runtime axiom audit was run. The source draft may need elaboration or tactic adjustments even within its stated structural scope.

These gates are not assumptions of the submitted theorems. They are explicitly excluded from the paper's proved claims and the Palomar target list.

## Verification level

| Item | Status |
| --- | --- |
| Mathematical structural arguments | Written and agent-reviewed; independent review of the complete bracketing module and wrappers found no mathematical defect |
| Lean structural proof source | Complete source, manually reviewed, uncompiled |
| Global counting proof | Proposed; transport and assembly gates remain |
| Challenge/Solution statement equality | Checked by reproducible generation |
| Challenge definition equality | Checked against theorem-free source extracts |
| Metadata schema | Passed official v0.4 schema validation in parent review |
| Proof holes or new axioms in Solution/dependencies | Static scan performed |
| Python candidate count vs independent enumeration | All fibres through five taxa |
| Candidate recognition vs pair assignments | All assignments through four taxa |
| Grammar relation vs actual DAG restrictions | 4,449 observations through four taxa |
| Palomar or journal submission | Not submitted |

Retained proposed results and proof sketches are in `docs/research-notes.tex`; the next researcher should begin with the two mathematical gates above, rather than infer completeness from the finite checks.
