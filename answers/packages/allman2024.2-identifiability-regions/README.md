# Identifiability boundaries for the hybrid node of a phylogenetic triangle

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formalization](docs/FORMALIZATION.md) · [Theorem map](docs/theorem-map.tsv) · [Verification](VERIFICATION.md) · [Credits](docs/CREDITS.md)

**Claimed** for the local placement comparison of `allman2024.2`. [Allman, Baños, Garrote-Lopez and Rhodes](https://doi.org/10.1007/s11538-024-01339-4) show that identifiability varies with the numerical parameters of a three-cycle. The tests below specify where the answer changes on a fixed block partition.

## When every block has a pair

Let the hybrid node be above block $X$. A rival fits if it can reproduce the quartet concordance factors with that node above $Y$ or $Z$. **The relative boundary consists exactly of the identifiable parameters admitting a limiting rival.** Thus identification can hold at a point with confusion arbitrarily close to it. A simultaneous equality of edge constraints is necessary on the limiting rival. A stationary stem constraint alone can bound a placement image but cannot cause a transition between placements.

Use edge parameters $e^{-\mathrm{length}}$. The inheritance probability, the tree edge of the cycle and the observable stems lie in $(0,1)$. The hybrid edges lie in $(0,1]$. The limiting test permits hybrid parameters in $[0,1]$ and stem parameters in $(0,1]$. A univariate sign test of degree at most three decides both kinds of fit, including isolated solutions. The paper gives the exact boundaries of a single image and of the ratio image, and polynomial equations containing the transitions.

## Singleton blocks

With singleton $S$ and larger blocks $A,B$, use their single entries $A,B$ and pair entry $m$. Set $\rho=m/(AB)$ and define

$$
I(t)=\rho^2 t-3\rho+2,\qquad
V(B,t)=(1-t)(2-\rho t(3-t))-B(1-\rho t)^2 .
$$

On the image of the indicated true placement, the criteria are

| True placement | Identifiable | Relative boundary |
| --- | --- | --- |
| $S$ | $\min(I(A),I(B))\ge0$ | $\min(I(A),I(B))=0$ |
| $A$ | $\rho>1$ and either $A\ge1$ or $V(B,A)\le0$ | $\rho>1$, $A<1$ and $V(B,A)=0$ |

Exchange $A,B$ for placement $B$. With two singletons the only identifiable placement is above the large block at scaled entry $s\ge1$. The boundary is $s=1$.

For each pattern, admitting the contracted tree node as a rival gives the same regions and boundaries. Wherever its local product data match a triangle, another placement already fits.

## Exact decisions

Use Python 3.10 or later and install the [requirements](checks/requirements.txt). The [solver](checks/triangle.py) accepts integers, fractions and decimal strings. Every entry is **three times a repeated quartet concordance factor**. The repeated value can be larger than the remaining one.

```sh
python3 -B checks/triangle.py --data 1/2 1/2 1/2 24/91 12/49 22/91
python3 -B checks/triangle.py --single 1/20 5/8 1/10
python3 -B checks/triangle.py --double 1
```

The `--data` order is $X,Y,Z,m_{XY},m_{XZ},m_{YZ}$, with placement $X$ required to fit. Here only $X$ fits, while $Y$ fits in the limit. The point lies on the identifiability boundary although it is interior to the $X$ image. The `--single` order is $m,A,B$. Here $I(A)=0$ but $I(B)<0$, so $S$ and $B$ both fit and the point is off the boundary. At `--double 1` only the large block fits.

Use `--image` in the same order as `--data` to check the $X$ image at arbitrary positive data. Use `--parameters g x h k pX pY pZ` for true cycle and stem parameters or `--ratios alpha beta tau` for the ratio image without stems in $0<\tau<1$.

## Scope

The model starts with the local multispecies coalescent formulas in Proposition 36(a) of the cited article. For hanging trees one can use pairs straddling their attachments. With varying external factors the paper reduces pair observations to relative weights and relates the boundary to the joint set of exterior parameters and data admitting a rival. These sets must reflect any restrictions on rooting and the remaining quartets. The local solver assumes fixed common exterior factors divided out. It does not infer the block partition, recover arbitrary exterior parameters or address sampling noise.

See the [replay guide](VERIFICATION.md) for the [Lean project](lean/TriangleRegions.lean), tests and `palomar-source.zip`. The package uses the [Apache 2.0 license](LICENSE).
