# Counting minimum triplet covers of a specified tree

Catalogue question **huber2017-minimum.2** asks how many minimum triplet covers a given unrooted binary phylogenetic tree has. A cover specifies which pairs of leaves to measure. Each internal vertex must have three leaves in its three incident branches with all three pairwise measurements present. A minimum cover on $n$ leaves uses $2n-3$ pairs. On six leaves there are **160** minimum covers for the tree with three cherries and **180** for the caterpillar. The counts refer to distinct sets of pairs on a fixed labelled tree. [Original question, Section 7(i)](https://doi.org/10.1007/s00285-017-1117-6) · [Paper](paper.pdf) · [LaTeX source](paper.tex)

The first formula gives the number of covers at every cardinality. For each internal vertex take a nonempty selection of its possible supporting triples. Their union forces a set of leaf pairs. A binomial coefficient counts the ways to complete that union to the requested size, and inclusion–exclusion sums over the selections. The first nonzero count is the number of minimum covers. Lean proves the identity for finite binary trees represented by their graph, using graph distances to locate the median. [Lean proof](TripletCount.lean)

The faster formula counts only minimum covers. Root the cover graph at the pair formed by any cherry. Its triangles and edges form an incidence tree. Cutting at a distinguished triangle splits this tree into three smaller counting problems. Every branch hanging from the corresponding phylogenetic tripod must go intact to one of two eligible subproblems. The recurrence uses $O(3^n\operatorname{poly}(n))$ integer operations. The paper proves this recurrence and a separate cherry-contraction identity by hand. [Exact counting program](count.py)

## Reproduce

Run the following in this directory. The example is the six-leaf tree with three cherries and prints `160`. The outer JSON list contains the three branches incident to any internal vertex. Each interior list below it has two children. Strings are distinct leaf labels.

```sh
printf '%s\n' '[["a","b"],["c","d"],["e","f"]]' | python3 count.py
python3 verify.py
lake exe cache get Mathlib.Tactic Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Combinatorics.SimpleGraph.Metric
lake build
```

| Result | Verification |
| --- | --- |
| Formula for the number of covers of every size | `TripletCount.sizeFormula_correct` |
| Formula for the number of covers of minimum cardinality | `TripletCount.minimumFormula_correct` |
| Tripod recurrence for minimum covers | Paper, Theorem 2. The Python checker compares the recurrence with direct enumeration on every unlabelled tree shape through nine leaves. |
| Number of extensions under cherry contraction | Paper, Theorem 3. |
| Size distribution on every shape through six leaves | The Python checker compares the signed formula with every subset of leaf pairs. |

The Lean proofs use Mathlib with Lean 4.37.0-rc1 and depend on `propext`, `Classical.choice` and `Quot.sound`. The Python scripts require Python 3.10 or newer and use its standard library. Run `pdflatex paper.tex` twice to build the PDF.
