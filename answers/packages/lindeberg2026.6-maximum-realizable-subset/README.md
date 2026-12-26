# Maximum realizable subsets of LCA comparisons

The [manuscript](docs/paper.pdf) proves NP-completeness of the decision problem and APX-completeness of the unweighted maximum-subset problem for unrestricted DAG witnesses. The reduction identifies the deletion optimum with the directed feedback vertex number. Every feasible subset of an encoded instance has a binary caterpillar witness.

The deterministic weighted algorithm constructs a caterpillar on the input labels and retains at least one third of individually possible weight. The bound also follows from the published proper-pair approximation by introducing auxiliary labels for singleton lower sides. The implementation directly handles singleton comparisons, loops and cyclic input.

## Reproduction

Run `python checks/verify.py` for exhaustive small reductions and tree-ancestry checks. To cross-check with the authors' closure implementation, put the pinned [RealLCA source](https://github.com/AnnaLindeberg/RealLCA/tree/583228a8185e7207f682020f91cf892a3b510c1f) on `PYTHONPATH` and run `python checks/official.py` with NetworkX 3.7.

Run `python checks/caterpillar.py input.json` with a taxon count `n` and comparison `rows` of the form `[a,b,c,d,weight]`. Labels are integers from zero to `n-1`. A repeated label specifies a singleton pair, and a missing weight defaults to one. The output gives the shallow-to-deep taxon order and the retained relation.

From `lean/`, run `lake build` and `lake env lean scripts/Audit.lean`. The registered declarations cover the exact graph criterion, deletion budget equivalence, the vertex-cover reduction and the local fraction of favorable first positions. Complexity-class consequences and the deterministic approximation are proved in the manuscript. [Comparator](lean/palomar/LcaSubset/comparator.json) · [Archive checksum](submission.sha256)
