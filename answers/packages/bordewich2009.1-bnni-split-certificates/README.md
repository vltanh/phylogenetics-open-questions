# Balanced NNI from arbitrary starts on bounded disagreements

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Verification](docs/REPORT.md) · [Solution](lean/palomar/BNNICertificates/Solution.lean)

Balanced NNI recovers the true binary topology whenever the strict consensus of the starting and true trees has maximum degree at most twelve and entrywise error is below one sixth of the shortest true internal edge. Unrestricted exact recovery is equivalent to the existence of a positive-margin certificate on every ordered pair of distinct binary trees sharing no internal split. At sixteen leaves every gain can equal one eighth of the shortest internal length.

For [Bordewich et al.](../../../questions/bordewich2009.1.json), the degree bound allows arbitrary starts through twelve taxa. For [Desper and Gascuel](../../../questions/desper2004.1.json), entrywise convergence in probability on a fixed taxon set suffices if the degree condition holds with probability tending to one. Unrestricted recovery remains open.

## Formal scope

Lean proves the positive-length alternative, shared-split preservation, exact lifting, termination and the unrestricted equivalence in the split model. Quantitative descent and recovery assume Table d. Lean proves equivalence to the finite list condition. The traversal for d = 12, the sixteen-leaf calculation, the graph correspondence, polynomial time and the statistical implication are outside Lean. The unconditional smallCertificate, boundedDescent and boundedRecovery at ten are propositions in EnumerationGoals without kernel proofs.

## Reproduction

The C++17 program tests an input size from 4 through 12. Each line reports coverage and the size of the first successful certificate. A failed pair or a traversal count mismatch causes a nonzero exit. To parallelize the start shapes on compilers supporting OpenMP, add `-fopenmp`. The Python check uses Python 3.10 or later with assertions enabled.

```sh
c++ -O3 -std=c++17 -Wall -Wextra -Wpedantic checks/certify.cpp -o certify
for k in 4 5 6 7 8 9 10 11 12
do
  ./certify "$k" || exit 1
done
python3 -B checks/split_audit.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

[Integer output](checks/certificates.txt) · [Comparison configuration](lean/palomar/BNNICertificates/comparator.json) · [Statement map](lean/palomar/BNNICertificates/formalization.yaml)
