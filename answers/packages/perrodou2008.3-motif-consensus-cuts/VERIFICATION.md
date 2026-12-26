# Verification

Run from this directory using Python 3.10 or later.

    python -B checks/verify.py

The standard-library reference checks 200 exact random objectives,
200 relaxation intervals, 200 exact common-orientation instances,
and 1,068 assignments in coherent anchored hardness fixtures.
It checks an optional missing motif example and 18 contextual
null screens on perfectly overlapping candidate windows.
[Recorded results](checks/results.json)

The PDF is built from the accompanying TeX. Challenge and Solution
share eight exact statement signatures, with eight unfinished proof
bodies in Solution. Lean and Comparator execution are deferred.
The archive and catalogue checks verify packaging and evidence
shape independently of the mathematical statements.
