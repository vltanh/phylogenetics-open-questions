# Exact quartet charge tables for the logarithm-free MQI algorithm

The indexed merge preprocesses Lin’s fixed disjoint class restrictions and complete quartet table in \(O(n^4)\) deterministic word-RAM time and space. Each exact charge query takes \(O(t^4)\) time for \(t\) classes. The transition count removes empty children and the symmetry that swaps the two children. The merge returns the minimum score and a minimizing witness.

[Manuscript](docs/paper.pdf) · [Review and verification](docs/REPORT.md) · [Reference](fast_charges.py) · [Example](examples/merge.json)

The reference accepts nested binary trees for the class restrictions, partitioning all taxa except the designated anchor. A quartet row [a,b,c,d] means the split ab|cd. Attach the anchor as a leaf adjacent to the returned tree’s root to obtain the unrooted witness. The Python reference uses a dictionary for table lookup. The manuscript specifies direct addressing for the deterministic bound.

~~~sh
python3 -B fast_charges.py examples/merge.json
python3 -B checks/verify.py | diff -u checks/results.json -
python3 -B checks/benchmark.py
(cd submission && sha256sum -c SHA256SUMS)
~~~

The [Lean proofs](lean/FastQuartetCharges/Main.lean), Challenge, Solution and Comparator metadata are in the [standalone archive](submission/palomar-submission.tar.gz).

~~~sh
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
~~~
