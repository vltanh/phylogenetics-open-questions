# Encoding semi-directed networks at every bounded level

For each \(k\geq 2\), a binary semi-directed network of level at most \(k\) is determined by its \(5k\)-leaf induced subnetworks among binary competitors of any level. Markers on occupied generator sides align the sides and their directions. Adding up to two leaves at a time recovers the ordered decoration. The manuscript gives a polynomial-time adaptive query algorithm for fixed \(k\). The optimal arity at higher levels remains open.

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Verification](docs/REPORT.md)

The Python decoder starts with an anchor restriction on a simple generator and accepts oracle answers with independently renamed interior vertices and permuted edge lists. Run the example and exact fixture from the package directory.

~~~sh
python3 -B encoding.py examples/level-four.json
python3 -B checks/verify.py | diff -u checks/results.json -
(cd submission && sha256sum -c SHA256SUMS)
~~~

The pinned Lean project verifies the source-component arithmetic, endpoint orientation, marker budget and finite word reconstruction after alignment. The [Palomar source archive](submission/palomar-submission.tar.gz) contains the Challenge, Solution, Comparator configuration, formalization metadata, executable, checks and manuscript.

~~~sh
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
~~~
