# How many votes force an unsupported rooted triple?

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source conventions](docs/source-audit.md) · [Proof guide](docs/FORMALIZATION.md) · [Local checks](SUBMISSION.md)

**`wilkinson2007.6` · Claimed · AI reviewed and Lean verified**

Triplet fit and the strict consensus of all maximizing trees can display `02|1` even when every binary input tree contradicts it. Three equally weighted trees suffice. Two never suffice, and for three trees the sharp minimum is six taxa. On five taxa a violating maximizer can tie an input.

The six-taxon example has unique maximizing topology `((1,3),((0,4),(2,5)))`. It scores 32 and every other topology scores at most 30, including unresolved candidates. Figure 1 shows the voters and the common separating cluster.

## Multiplicities

For the inputs $A,B,C$ of Figure 1, with counts $a,b,c$ and $N=a+b+c>0$, the maximum is

$$\max\{11a+10b+11c,\ 5N+15\max(a,b,c)\}.$$

The first term is the example tree's score and the second is the best input score. An unsupported resolution survives strict consensus exactly when the first term is larger. At equality the example ties a maximizing voter. Figure 2 gives the corresponding open triangle.

Further profiles on six taxa give the same strict violation at every size $N\ge3$. The four-voter caterpillar example in Section 6 has score 40, with at most 39 for a different topology and at most 38 for a proper contraction.

[Lean proofs](lean/TripletStar.lean) quantify over arbitrary valid binary refinements and retained clusters. The [theorem map](docs/theorem-map.tsv) connects the manuscript to the [Challenge](lean/palomar/TripletStar/Challenge.lean), [Solution](lean/palomar/TripletStar/Solution.lean) and [Comparator](lean/palomar/TripletStar/comparator.json).
