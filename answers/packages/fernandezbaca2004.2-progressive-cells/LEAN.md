# Draft Lean statements

| Paper | Lean declaration in ProgressiveCells | Unfinished proof |
| --- | --- | --- |
| Theorem 1 | trace_region | Show that the mixed inequalities determine the prescribed feasible trace |
| Theorem 1 | fixed_guide_trace_injective | Restrict rows, erase inserted all-gap columns, and recover each path |
| Lemma 1 | inward_probe | Prove the rational interpolation preserves both feasibility and the strict discrepancy |
| Lemma 1 | face_ties | Derive constancy of ties across a face from affine interpolation in both directions |
| Theorem 2 | refinement_certificate | Produce exact trace cells and the bounded transcript of rational oracle queries |

The generic staged system represents complete decision traces separately from alignment columns. The alignment theorem uses distinct row indices and the left, right and joint column moves. For a fixed guide, this connects the trace count to the number of output alignments. The query theorem represents the mathematical transcript and its explicit bound. The manuscript gives the bit-complexity analysis of the rational geometry and merge oracle. The exact rational executable check implements the geometric refinement and exercises one example of a dynamic programming merge oracle.

All five proof bodies are unfinished. The Challenge repeats the definitions and statements, and the Solution forwards each statement to the library. Lean, Lake, and Comparator have yet to run.
