# Which logDet triples can a level-1 species network produce?

[Manuscript](docs/paper.pdf) · [Source](docs/paper.tex) · [Lean statements](lean/palomar/LogDetBound/Challenge.lean) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

Catalogue questions allman2022.1 and allman2022.2 concern population distances under the mixture of coalescent mixtures in Allman, Baños and Rhodes (2022). The model uses binary ultrametric rooted level-1 networks, independent parent choices, positive tree lengths, nonnegative hybrid lengths and a common substitution clock within each class.

## Distance regions

Let $u,v,w$ be the logDet distances for pairs $ab,ac,bc$. All are positive. For alphabet size $k\ge2$, put $x=\exp(-ku)$, $y=\exp(-kv)$ and $z=\exp(-kw)$. These are ratios of population pattern determinants to the determinant of the common diagonal marginal matrix.

| Shape and labels in Figure 1 | Raw distance conditions |
| --- | --- |
| Tree type with sisters $a,b$ | $u<v=w$ |
| $3_2$-cycle with sisters $a,b$ | $v=w$ and $u<2v$ |
| Balanced 4-cycle with hybrid descendant $a$ | $u,v<w$ and $x+y<1+z$ |
| Skew 4-cycle with hybrid descendant $a$ and $b$ above $c$ on the long arm | $v,w<u$ and $u<v+w$ |

Permute the labels and coordinates together. For distances normalized to sum one, drop the balanced sum constraint $x+y<1+z$. The sister coordinate of a $3_2$-cycle fills $(0,1/2)$, excluding the dashed extension in [Figure 13](https://pmc.ncbi.nlm.nih.gov/articles/PMC9192096/). The [source discussion](docs/source-audit.md) explains which entry times depend on the root position.

## Exact checks

The [region calculator](checks/regions.py) accepts either rational determinant ratios or rational normalized distances in the order $ab,ac,bc$. Its labels assume the placements in the table.

```sh
python3 -B checks/regions.py 2/3 2/3 1/4
python3 -B checks/regions.py 4/9 4/9 1/16
python3 -B checks/regions.py --simplex 1/2 1/4 1/4
```

The balanced cycle excludes the first ratio triple and admits the second. The last command checks the excluded triangle endpoint.

The [matrix screen](checks/screen.py) tests necessary conditions for arbitrary finite sister replication. For JSON keys `p`, `A` and `B`, use integers or quoted rational or decimal entries.

```sh
python3 -B checks/screen.py checks/example-rejected.json
python3 -B checks/screen.py checks/example-boundary.json
```

The rejection certificate is a principal minor of $-3/80$. The boundary example has zero determinant margin. Equality is possible for replicable laws and impossible for the source triangle. These checks concern population moments. They supply no calibration for finite empirical counts.

## Proof boundary

Lean proves the first successful merger identities for a triangle, matrix exponential and site inequalities, strict Schur bound, averaged order, rooted 4-cycle conditions, generator, exponential waiting-time transforms and exact scalar witness equivalences for raw and normalized triples. A separate finite-law theorem gives a weak bound from arbitrary sister replication.

The formalization starts at the pair experiments, ordered matrices and explicit scalar witnesses. The manuscript uses the source model to restrict a genealogy to a pair, interpret the topology and implement the age and population choices on each network. Construction of a graph-valued coalescent, its sampling consistency theorem, numerical examples and Python checks are outside the kernel proofs.

See [credits](docs/CREDITS.md) for attribution.
