# Lean scope

[History](lean/TandemEventFPT/History.lean) proves that the search returns precisely the valid schedules replaying to the requested copy count. It bounds the number of living copies and the history list and shows that site and edge summations commute.

[Metric](lean/TandemEventFPT/Metric.lean) proves that the bounded three-copy problem reduces to a median. It proves the tagged distance laws and the equivalence of tandem feasibility at cost three with satisfiability of a formula decoded from the terminal words.

Fixed-tree dynamic programming, its arithmetic runtime, the Max-Cut reduction, and the polynomial encoding and evaluation of the metric are manuscript results. The Lean metric is parameterized by a decoder.

Run `lake build` and `lake env lean scripts/Audit.lean` from `lean`. The [Comparator configuration](lean/palomar/TandemEventFPT/comparator.json) selects the Challenge and Solution declarations for the Lean, NanoDa and verified Con-Ron kernels.
