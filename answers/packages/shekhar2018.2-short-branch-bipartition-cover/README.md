# Bipartition cover under the multispecies coalescent

[Manuscript](docs/paper.pdf) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

The sample size for **bipartition cover** controls whether a search restricted to observed gene-tree splits can represent the species tree. The bounds concern independent exact gene-tree topologies under the multispecies coalescent. They do not guarantee correct selection among the available trees.

## Bounds for `shekhar2018.2`

Write $n$ for the taxon count, $f$ for a lower bound on the length of every rooted internal population edge, and $0<\delta<1/2$ for the tolerated probability of missing a split.

* Over all finite positive lengths, the worst-case budget is $\Theta(2^n\sqrt n\log(n/\delta))$. The upper bound uses a rooted monophyly floor. Nested splits of a near-star caterpillar give the lower bound.
* For fixed $f>0$ the budget is $\Theta_f(\log(n/\delta))$. Wrong mergers in disjoint protected triples force missing splits.
* For $f\ge f_0>\log 3$ it is $\Theta_{f_0}(1+\log(n/\delta)/f)$. If both $f$ and $\log(n/\delta)/f$ diverge, the budget is asymptotic to $\log(n/\delta)/f$. When $f$ tends to zero with $n$, the paper gives explicit bounds and the sharp joint order remains open.

## Sample cap

```sh
python3 bound.py 10 --delta 1/20
python3 bound.py 10 --delta 1/20 --minimum-length 3
```

The first command gives a sufficient budget of 2,180 loci. The lower bound of three coalescent units in the second command gives a sufficient budget of three loci. The [calculator](bound.py) uses the larger of the clade floor and the exponential rate $f-\log 3$, rounded conservatively.

The [formalization](lean/palomar/BipartitionCover/formalization.yaml) identifies the finite-law and calculus inputs. The [source archive](palomar-source.zip) includes the paper and reproducible checks under the [Apache license](LICENSE).
