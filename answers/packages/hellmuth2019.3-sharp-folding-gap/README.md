# The image and sharp parsimony gaps of terminal-arc folding for gene tree reconciliation

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formalization](docs/FORMALIZATION.md) · [Proof map](docs/theorem-map.tsv) · [Replay](VERIFICATION.md) · [Source archive](palomar-source.zip)

**Claimed** for `hellmuth2019.3`. In the example in Figure 6 of [Hellmuth, Huber and Moulton](https://doi.org/10.1007/s00285-019-01414-8), **one hybrid suffices** for reconciliation. Requiring the network to display every informative triple forces at least two hybrids in a common block. The cleaned fold attains that lower bound. The paper gives the exact Pareto frontiers for this input, including the effect of parallel arcs.

## Outputs and costs

The cleaned output $N^*$ ranges over exactly the simple planted networks in which every hybrid has a leaf child. For such a network with $s$ species and indegree excess $r$, the possible gene counts are precisely $g\ge s+r$. The paper gives a subtree test for every displayed cluster of size at least two.

Use vectors $(h,r,t,v,e,\ell)$ of hybrid count, indegree excess, tree vertex count, total vertices, arcs and maximum hybrids per block. Fix $s\ge2$, $g\ge s$ and put $m=\min(s,g-s)$. Set $p=1$ when every admitted host needs a hybrid and $p=0$ otherwise. Positive hybrid optimum requires $g>s$.

| Bound | Cost vector |
| --- | --- |
| Fold upper bound $M$ | $(m,g-s,g-1,g+s+m,2g-1+m,m)$ |
| Host lower bound $L_0$ | $(0,0,1,s+2,s+1,0)$ |
| Host lower bound $L_1$ | $(1,1,2,s+4,s+4,1)$ |

For each coordinatewise nondecreasing score $f$, the greatest additive gap is $f(M)-f(L_p)$. If $f(L_p)>0$, the greatest ratio is $f(M)/f(L_p)$. These bounds are attained by the same binary input for each feasible budget. The comparison class may allow parallel arcs, require terminal hybrids or require individual display of all informative triples, independently.

For $s\ge3$ another binary family has two genes per species, a single duplication and disjoint child species sets at each speciation. Its binary fold has $s$ hybrids. A binary network with one hybrid is optimal for reconciliation.

## Verification

The [Lean project](lean/FoldingGap.lean) encodes the source fold, cleanup, general event placements, displayed subdivisions, switching, costs, witnesses and bounds. The classification concerns the simple output of Definitions 5, 7, 9 and 10 on well-behaved inputs. Alternative operations identifying repeated internal subtrees and the algorithmic problem of finding an optimal host for arbitrary input are separate questions.

```sh
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/comparator.py
python3 -B checks/check_package.py
```

See [verification instructions](VERIFICATION.md) for dependencies, the audit of declarations, kernel replay, manuscript checks and archive verification. Licensed under [Apache 2.0](LICENSE).
