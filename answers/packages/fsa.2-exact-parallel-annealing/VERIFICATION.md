# Verification

Run from this directory with Python 3.10 or later.

    python -B checks/verify.py

The verifier compares 600 full exact serial and batched contraction
traces from coherent synthetic posterior samples in five row layouts.
These runs include 406 batches of width greater than one. It checks
1,020 subsets of circular interaction fixtures, independent diagonal
fixtures with batch widths up to 32, thirteen forced serial growth
families, and a batch of positive infinite priorities. A two-process
run checks the same accepted trace as the serial implementation.
[Recorded output](checks/results.json)

The serial reference tests a candidate by rebuilding its entire
sequence-order quotient and checking for a cycle. The batch algorithm
uses original-DAG reachability and a graph on the proposed pairs.
The paper proves both their agreement for a certified prefix and the
dynamic priority invariant. Runtime estimates count exact arithmetic
operations. The package does not benchmark networking or speedups in
the native FSA executable.

The PDF is built from the included TeX. Challenge and Solution have
seven matching statements and seven unfinished proof bodies in Solution.
Lean and Comparator execution were deferred. The schema, source pins,
and standalone ZIP checks are separate from theorem verification.
