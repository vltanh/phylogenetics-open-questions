# A six-point counterexample to the coherent-decomposition conjecture

Koolen and Moulton refute `bandelt1992.2` with the explicit example on pp. 447–448 of *A Note on the Uniqueness of Coherent Decompositions*, Advances in Applied Mathematics 19(4), 444–449 (1997). Their example uses a proper metric on six points. [Koolen and Moulton](https://doi.org/10.1006/aama.1997.0544) · [Author-uploaded copy](https://www.researchgate.net/publication/243026543_A_Note_on_the_Uniqueness_of_Coherent_Decompositions)

## Definitions and the original claim

For a metric $d$ on a finite set $X$, Bandelt and Dress allow $d(x,y)=0$ for distinct labels. They put $P(d)=\{f\in\mathbb R^X:f(x)+f(y)\ge d(x,y)\text{ for all }x,y\in X\}$. A decomposition $d=\sum_i d_i$ on $X$ is coherent if $P(d)=\sum_i P(d_i)$, with a Minkowski sum on the right. A nonzero metric $u$ belongs to $M(d)$ when some positive multiple of $u$ is a summand of a coherent two-term decomposition of $d$. The conjecture on p. 97 says that $M(d)$ is simplicial for every finite metric, with a unique coherent decomposition of $d$ into linearly independent generators of the cone. Koolen and Moulton give the same metric and coherence definitions on pp. 444–445. [Bandelt and Dress, §5, pp. 89, 94–97](https://doi.org/10.1016/0001-8708(92)90061-O) · [Koolen and Moulton, pp. 444–445](https://doi.org/10.1006/aama.1997.0544)

## The witness

Let $X=\{A,B,C,D,E,F\}$. The metric $d$ in Figure 1 assigns distance $2$ to $CD$, $EF$, and each pair with one label in $\{A,B\}$ and one in $\{C,D,E,F\}$. All other off-diagonal distances are $4$. Koolen and Moulton give two decompositions of this same metric. [Example and Figures 1–2, pp. 447–448](https://doi.org/10.1006/aama.1997.0544)

| Coherent decomposition | Summands on the original label set |
| --- | --- |
| $d=u+v$ | $u$ is the pullback of the unit-edge graph metric of $K_{2,3}$ with classes $\{A,B\}$ and $\{C,D,EF\}$, where $EF$ identifies $E$ and $F$. The analogous metric $v$ identifies $C$ and $D$, giving classes $\{A,B\}$ and $\{CD,E,F\}$. |
| $d=\delta_S+\delta_{S'}+k$ | The unit split metrics correspond to $S=ACD\mid BEF$ and $S'=AEF\mid BCD$. The unit-edge graph metric $k$ is that of $K_{2,4}$ with classes $\{A,B\}$ and $\{C,D,E,F\}$. |

The paper establishes coherence of the first sum through the tight-span vertex criterion in Lemma 1.2 and identifies the second sum as the coherent split decomposition. Bandelt and Dress show that the $K_{2,3}$ metric is prime. Koolen and Moulton invoke Lemma 1.1 to pass primeness from those quotients to $u$ and $v$. They also verify that $k$ is prime using its four $K_{2,3}$ subgraphs. Each split metric is prime because in any metric sum for it, both summands vanish within each split block. The triangle inequality then makes each summand constant across the split, so each is proportional to the split metric. [Bandelt and Dress, p. 95](https://doi.org/10.1016/0001-8708(92)90061-O) · [Koolen and Moulton, Lemmas 1.1–1.2 and Example](https://doi.org/10.1006/aama.1997.0544)

## Why the cone is nonsimplicial

A summand $a$ of either coherent sum is in $M(d)$. Indeed, grouping all other terms as $b$ gives $P(d)\subseteq P(a)+P(b)\subseteq P(d)$ by the original coherence equality and the defining inequalities. Bandelt and Dress state on p. 97 that $M(a)$ is a face of $M(d)$ when $a\in M(d)$. Since $a$ is prime, $M(a)=\mathbb R_{\ge0}a$, so $a$ spans an extreme ray. The five summands have distinct sets of zero-distance pairs, hence span five distinct rays. The equality $u+v-\delta_S-\delta_{S'}-k=0$ makes those rays linearly dependent. This directly disproves simpliciality as formulated in the original conjecture. [Bandelt and Dress, p. 97](https://doi.org/10.1016/0001-8708(92)90061-O) · [Koolen and Moulton, pp. 447–448](https://doi.org/10.1006/aama.1997.0544)

## Prior catalogue evidence

The catalogue already reported a negative answer based on Sturmfels and Yu, whose Proposition 4 counts 197 simplicial types among 339 types of maximal cones in $MF_6$. Dress, Huber and Moulton discuss coherent specializations in §5, p. 137, and list the 1997 counterexample paper as reference 24 on p. 139. The direct 1997 construction settles the exact question. The source check covered the catalogue, the archived outcomes and GitHub pull requests in all states, using the stable ID, “coherent decomposition” and the 1997 article title. [Sturmfels and Yu](https://doi.org/10.37236/1797) · [Dress, Huber and Moulton](https://doi.org/10.4171/dms/2/5)

OpenAI Codex located the published counterexample and checked its match to the catalogue question. Mathematical credit belongs to Koolen and Moulton for the counterexample and to Bandelt and Dress for the conjecture.
