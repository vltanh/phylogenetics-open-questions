# dowden2010.1 · Large minimal definitive quartet sets

[Research paper](paper.pdf) · [LaTeX source](paper.tex)

Let $M(n)$ be the largest size of an inclusion-minimal definitive quartet set on $n$ taxa, and $C(n)$ the corresponding maximum for caterpillars. Dowden asked whether $2n-8$ could be improved. Dietrich, McCartin and Semple answered with $\lfloor(n-2)^2/4\rfloor$. [Dowden](https://arxiv.org/abs/1101.5302) · [Dietrich, McCartin and Semple](https://doi.org/10.1016/j.ipl.2012.06.001)

The construction in this directory joins two minimal definitive caterpillar systems and retains every local deletion witness. For $a,b\ge3$ it gives

$$ C(a+b) \ge C(a)+C(b)+(a-1)(b-1). $$

One balanced join attains at least $\lfloor(n-2)^2/4\rfloor+n-6$ quartets for $n\ge6$. This exceeds both previous bounds for every $n\ge7$. Recursive balanced joins attain the following exact size for every $n\ge3$, with $h=\lfloor\log_2 n\rfloor$.

$$ F(n) = \binom n2-(h+1)n+2^{h+1}-1. $$

Among compositions built from the three seeds of orders 3, 4 and 5, this count is optimal over every choice of binary splits. [CompositionOptimal.lean](CompositionOptimal.lean)

Together with $M(n)\le\binom{n-2}{2}$, this proves both $C(n)/n^2$ and $M(n)/n^2$ tend to $1/2$. The upper bound also follows from the affine-space representation of Keijsper and Pendavingh, and has an independent real split-metric Lean proof in the companion directory. Equality of $C(n)$ and $M(n)$ at every order remains open. [Companion upper bound](../dowden2010.3-definitive-quartets/README.md) · [Keijsper and Pendavingh](https://arxiv.org/abs/1308.5206)

The rectangle of cross-block quartets and the single four-endpoint observation are due to Shutters, Vakati and Fernández-Baca. Their full rectangle is minimally incompatible. Removing one corner and prescribing both local trees makes the remaining observations uniquely determine the assembled caterpillar. [Shutters, Vakati and Fernández-Baca](https://doi.org/10.1186/1748-7188-8-11)

## Verification

Run these commands in this directory with Lean 4.19 and Python 3.10 or newer.

```sh
lake build
python3 verify.py
python3 composition.py
```

| Verified statement | Entry point |
| --- | --- |
| The mixed split and attachment sides are forced, even for unresolved competitors. Trees satisfying the cross-block observations and the same two restrictions coincide. | [GridSplits.lean](GridSplits.lean) and [GridUnique.lean](GridUnique.lean), `Grid.unique_of_restrictions` |
| Four-component assembly preserves both restrictions and realizes the requested prefix cuts. | [QuartetAssembly.lean](QuartetAssembly.lean) |
| The combined quartet system defines a caterpillar. Every quartet has four distinct taxa and a private deletion witness. | [Compose.lean](Compose.lean), `Grid.compose_minimal` and `Grid.realized_join` |
| Actual examples attain the combined quadratic bound and the closed count $F(n)$ for every order. | [GridBases.lean](GridBases.lean), [BalancedBound.lean](BalancedBound.lean), [AllOrders.lean](AllOrders.lean), `Grid.improved_quadratic` and `Grid.exact_all_orders` |
| Independent explicit examples have seven quartets on seven taxa and eleven on eight. | [LargeMinimalQuartets.lean](LargeMinimalQuartets.lean), `sharp7` and `sharp8` |
| Exhaustive enumeration gives $M(4),\ldots,M(8)=1,2,4,7,11$ and all counts by unlabelled shape. | [verify.py](verify.py) |
| A separate split-based implementation constructs every deletion witness for balanced joins through 24 taxa. | [composition.py](composition.py) |

Lean works in the compatible-split representation of unrooted trees. Buneman’s split-equivalence theorem identifies these finite families with the usual leaf-labelled graph trees. The finite upper bounds for seven and eight leaves use the exhaustive Python computation. The real limit follows in the paper from the kernel-checked lower and upper bounds.
