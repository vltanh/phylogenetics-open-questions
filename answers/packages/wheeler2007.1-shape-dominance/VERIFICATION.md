# Verification

`python checks/verify.py` compares the two dynamic programs against literal projected gap runs. Cases vary width from zero through four, profile height from one to three, and include all-gap rows, terminal gaps, double gap disappearance, and signed position-dependent costs. The seeded sample has 140 profile pairs and 11,932 exhaustive directed comparisons of reachable distinct shapes. The exact bound beats the independent maximum for 391 comparisons. A separate replicated two-anchor check uses one through eight copies of each row, comparing all legal suffixes of the witness cell.

Both variants return a traceback checked against the independent scorer. These are synthetic arithmetic and correctness checks. Benchmark recovery and production Opal runtime were outside their scope.

The manuscript was built with Tectonic. The Palomar metadata, Lean statement files and archive were checked statically. All six mathematical proofs in `lean/ShapeDominance/Main.lean` remain unfinished. Lean, Lake and Comparator execution were deferred.
