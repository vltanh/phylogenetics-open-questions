# Multicopy quartet inference with ASTRAL-X

Adjacent occurrences of a species give signed corrections at their least common ancestors. The corrected counts and an exterior traversal evaluate the ASTRAL-Pro per-locus score in linear work per tripartition after preprocessing. Speciation guides complete missing species and retain the required splits. The CPU adapter runs the native ASTRAL-X search over those transitions, with exact weights and an independent check of the traceback. Class margins and finite witness probabilities give sufficient conditions for recovery.

The CPU implementation uses rooted binary families with valid fixed speciation and duplication tags, including duplication followed by loss. It optimizes the ASTRAL-Pro score over the represented species trees. An unrestricted optimum requires an adequate graph. The recovery bounds assume the stated margins and witnesses. Neither biological tag accuracy nor GPU performance follows from the analysis.

[Paper](../../../answers/packages/astral-x.3-multicopy-scoring/docs/paper.pdf) · [Proof map](../../../answers/packages/astral-x.3-multicopy-scoring/docs/FORMALIZATION.md)
