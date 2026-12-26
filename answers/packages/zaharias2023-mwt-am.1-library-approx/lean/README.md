# Alignment merging

Lean verifies integer score rounding and gap transfer, witness representations, extension of partial traces, greedy conditional averages, the support bound and transfer from marked optima. Both problems share the ordered-label model. The complexity result uses the separate trace gap, the Unique Games Theorem and the bounded difference theorem. The manuscript supplies the alignment interpretation, prefix recurrence, feasibility test and running times.

Run `lake build` and `lake env lean scripts/Audit.lean`. The [proof map](../README.md) relates the library to the manuscript. [Challenge](palomar/LibraryTrace/Challenge.lean) lists comparison targets. [Solution](palomar/LibraryTrace/Solution.lean) imports the implementation independently.
