# When a sample of clock trees has the star as its tropical Fréchet mean

[Paper](docs/paper.pdf) · [Source](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

For a symmetric array $v$ on the taxon pairs, squared tropical loss against $u$ is the squared range of $v-u$. A constant array represents the star. The [question of Monod, Lin, Yoshida and Kang](https://doi.org/10.1007/s10013-026-00795-w) concerns computation and stickiness of these means.

## How many observations force the star?

Let $M=\binom n2$, $L=2M$ and $n\ge 3$. Give each observation an independent uniform permutation of its leaf labels.

* If the tree ranges are $R_i\le B$ with $B>0$, put $W=\sum_i R_i/B$. The star is the unique empirical mean with probability at least $1-\delta$ when $W\ge32L\log(4L/\delta)$.
* For a common positive range the worst-case sample size has order $M\log(M/\delta)$ for $0<\delta\le1/2$. With one short pair per input, missing a pair leaves a competing array at exactly the star loss.
* The upper bound applies to tree candidates as well as general symmetric arrays. The lower bound uses the full projective space.

## Population and deterministic bounds

For a label-exchangeable ultrametric law with finite second moment the unique mean is the star. The sharp uniform ambient growth coefficient is $2\mathbb E[R]/M$. An all-star law has exactly quadratic loss. A deterministic certificate for binary samples with designated deepest cherries and root outgroups persists on open sets of heights and weights.

The star calculation is a partial answer to `monod2026.5`. The [companion draft](https://github.com/vltanh/phylogenetics-open-questions/blob/0ddd058bb2fcaba1455811d64185787f8f94aeef/answers/packages/monod2026.2-star-stickiness/docs/paper.pdf) treats general point criteria and computation on tree space.
