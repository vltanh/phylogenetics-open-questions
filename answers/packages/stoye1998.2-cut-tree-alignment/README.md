# Cut-constrained joint alignment and tree search

**Question** [stoye1998.2](../../../questions/stoye1998.2.json)

The [manuscript](docs/paper.pdf) combines Stoye's arbitrary-row DCA cut routine with the fixed-tree alignment recurrence of Sankoff. Each candidate topology is scored by an optimal alignment that respects the common cuts, under integer metric costs per alignment column. A path-packing bound can rule out topologies before scoring them. The search accepts strictly improving nearest-neighbor interchanges and stops at a local optimum for the common cuts.

The four-leaf example changes the split from \(01\mid23\) to \(02\mid13\) and moves the gap in rows 0 and 2. The score drops from 4 to 3. The guarantees apply to the returned alignment under the supplied block width and topology neighborhood. The running time grows exponentially with the number of rows.

From the package directory, run the unit-cost reference program and finite checks.

~~~sh
python checks/search.py checks/example.json
python checks/verify.py
~~~

The checks compare the column and alignment recurrences with exhaustive enumeration on 256 four-row instances and verify the topology search on four and five taxa. The reference program outputs the alignment at each accepted topology. Its input uses ungapped strings, unit mismatch and gap costs, and a supplied unrooted binary tree with integer vertex labels.

The [draft Lean](lean/CutTreeAlignment/Main.lean) states the cut, scoring, packing, descent and quartet claims. The postorder column solver is described using Sankoff's recurrence in the manuscript. The Lean descent statement abstracts over the NNI relation and expresses the score and pruning invariants. Nine proof bodies remain unfinished. The [standalone Palomar source archive](submission.zip) includes the manuscript, checks and the pinned Lean project. Lean and Comparator compilation were deferred.
