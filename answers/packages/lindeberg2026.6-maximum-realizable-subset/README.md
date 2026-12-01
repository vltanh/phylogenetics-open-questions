# Maximum realizable subsets of least-common-ancestor comparisons

Given observations about how pairs of taxa are related, compatibility with some DAG can be tested in polynomial time. Selecting the maximum number of compatible observations is APX-complete, even on three-layer input confined to proper pairs. A deterministic algorithm returns a binary caterpillar and a subrelation of weight at least one third of all individually feasible observations. [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source bridge and checks](docs/REPORT.md)

The first command runs the finite tests. The second runs the approximation algorithm on a JSON instance.

~~~sh
python3 checks/verify.py
python3 checks/caterpillar.py instance.json
~~~

For example, the following instance gives weight four to the request that the ancestor of 0 and 1 be below the ancestor of 0 and 2. When selected alone this comparison requires strict ancestry.

~~~json
{"n":3,"rows":[[0,1,0,2,4],[0,2,0,1,1]]}
~~~

The output lists the shallow-to-deep leaf order and the retained observations with weights. A repeated taxon encodes a singleton, and the optional fifth field defaults to one. Multiple copies of an observation combine additively.

The draft Lean package has five unfinished implementation proofs. [Draft declarations](lean/LcaSubset/Results.lean) · [Standalone Palomar metadata](lean/palomar/LcaSubset/formalization.yaml)
