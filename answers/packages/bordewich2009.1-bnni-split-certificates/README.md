# Balanced NNI on bounded disagreements

Balanced nearest-neighbor interchange recovers a positive binary tree metric from every starting tree on up to ten taxa. On any number of taxa, recovery holds if every vertex of the strict consensus between the true and starting trees has degree at most ten. Entrywise errors below one sixth of the shortest true internal edge are allowed. The unrestricted arbitrary-start question remains open. [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Hypotheses and verification](docs/REPORT.md)

From this package directory, use a C++17 compiler and Python 3.10 or later. Each output line includes the number of pairs for which the search failed to certify the required gain.

```sh
c++ -O3 -std=c++17 -Wall -Wextra -Wpedantic checks/certify.cpp -o certify
for k in 4 5 6 7 8 9 10; do ./certify "$k" || exit 1; done
python3 checks/split_audit.py
```

The [Palomar source](lean/palomar/BNNICertificates/formalization.yaml) indexes five statements. Five library proofs are unfinished. Lean compilation and comparator execution are deferred.
