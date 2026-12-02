# Poisson equilibrium lengths in the statistical-alignment homology test

Hein et al. compare two unaligned words under a common ancestor a finite time in the past and under independent draws from the equilibrium word distribution. Page 275 identifies the geometric equilibrium length as a specific weakness. This matters for the test itself because its independent model generates the sequence lengths along with their letters. [Hein et al., pp. 274–275, “Statistical alignment based test,” steps (1)–(3), and Fig. 10 bottom](https://doi.org/10.1006/jmbi.2000.4061).

## A stationary replacement

In the Poisson indel process (PIP), insertion has constant total rate $\lambda>0$, and each residue dies at rate $\mu>0$. The substitution generator $\theta$ is reversible with stationary letter probabilities $q$. Theorem 1 gives the matching local and global constructions, and Proposition 2 gives reversibility and stationary length $N\sim\mathrm{Poi}(\rho)$, where $\rho=\lambda/\mu$. Section 2.1 also specifies iid stationary residues. Consequently a word $x=x_1\cdots x_m$ has stationary probability
$$
\pi_\rho(x)=e^{-\rho}\frac{\rho^m}{m!}\prod_{i=1}^m q(x_i).
$$
For a mean length greater than one the Poisson law is peaked away from zero. Its variance is $\rho$, whereas the geometric law with the same mean has variance $\rho(1+\rho)$ and a mode at zero. [Bouchard-Côté and Jordan, §2.1 p. 1162, Theorem 1 and Proposition 2 p. 1163, SI §1](https://www.stat.ubc.ca/~bouchard/pub/sup-Bouchard2013Evolutionary.pdf).

## The likelihood of the observed pair

The following pair formulas apply the published Poisson representation to the two-leaf tree with total separation $t$. A root residue survives in both tips with probability $e^{-\mu t}$. The intensity of columns visible in both tips is therefore $h=\rho e^{-\mu t}$. Each tip has total visible intensity $\rho$ by stationarity, so each kind of single-tip column has intensity $\rho-h$. The total nonempty-column intensity is $\Lambda=2\rho-h$. With $K_t=e^{t\theta}$ and $-$ denoting a gap the respective column weights are
$$
w_t(a,b)=h q(a)K_t(a,b),\qquad
w_t(a,-)=(\rho-h)q(a),\qquad
w_t(-,b)=(\rho-h)q(b).
$$
The first formula follows by summing over the root letter and using detailed balance to join the two substitution paths into a path of length $t$. Letter-blind deletion leaves the stationary letter probabilities in either single-tip case. [Bouchard-Côté and Jordan, Theorem 1 and §3 p. 1163, SI §§1–2](https://www.stat.ubc.ca/~bouchard/pub/sup-Bouchard2013Evolutionary.pdf).

For an ordered alignment $A=(c_1,\dots,c_k)$ with every column visible in at least one tip, the Section 3 formula gives $p_t(A)=e^{-\Lambda}\prod_{\ell=1}^k w_t(c_\ell)/k!$. The joint mass $J_t(x,y)$ of the raw words is the sum over the ordered alignments that project to $x,y$. The sum uses each gap pattern once and includes adjacent columns with gaps on opposite sides. A direct evaluation uses the prefix and alignment-length coordinates of the published PIP dynamic program. In the pair test one adds the incoming alternatives in each cell and sums the terminal cell over alignment lengths. Concretely, let $D_{i,j,k}$ be the sum of products of column weights for length-$k$ alignments of the two prefixes. Start with $D_{0,0,0}=1$, and add the following terms whenever the needed prefix letters exist, taking all unavailable states as zero:
$$
 D_{i,j,k}=
   w_t(x_i,-)D_{i-1,j,k-1}
  +w_t(-,y_j)D_{i,j-1,k-1}
  +w_t(x_i,y_j)D_{i-1,j-1,k-1}.
$$
Each alignment has one last column, so these contributions partition the paths. For $m=|x|$, $n=|y|$, multiply $D_{m,n,k}$ by $e^{-\Lambda}/k!$ and sum over $k$. The published linear bound is for one specified alignment. The prefix calculation for the pair test uses at most $O((m+1)(n+1)(m+n+1))$ arithmetic operations after the weights are available. [Bouchard-Côté and Jordan, §3 and SI §2](https://www.stat.ubc.ca/~bouchard/pub/sup-Bouchard2013Evolutionary.pdf), [Maiolo et al., Methods, “Dynamic programming algorithm under PIP,” pp. 3–4, eqs. (6)–(8) and Fig. 2](https://doi.org/10.1186/s12859-018-2357-1).

As $t\to\infty$, $h\to0$ and only columns visible in one tip contribute to the limit. Each of the $\binom{m+n}{m}$ interleavings, with internal word orders fixed, has likelihood
$$
 e^{-2\rho}\frac{\rho^{m+n}}{(m+n)!}
 \prod_i q(x_i)\prod_j q(y_j).
$$
Their sum is exactly $\pi_\rho(x)\pi_\rho(y)$, including when one word is empty. Thus independent equilibrium sampling gives the same raw-pair law as the infinite-separation limit of this PIP alternative. [Bouchard-Côté and Jordan, Theorem 1, Proposition 2 and §3 p. 1163, SI §§1–2](https://www.stat.ubc.ca/~bouchard/pub/sup-Bouchard2013Evolutionary.pdf).

With fitted parameters the original statistic becomes $U=-2\log(J_t(x,y)/[\pi_\rho(x)\pi_\rho(y)])$. Its bootstrap simulates independently from the two stationary Poisson word laws at the fitted parameters, refits the joint model for each replicate and reevaluates the statistic. Smaller values favor a finite common ancestor. This maps the original procedure to the published PIP model. Its size and power on empirical protein families still require validation. [Hein et al., p. 274 and Fig. 10 bottom](https://doi.org/10.1006/jmbi.2000.4061).

## Earlier and wider models

Miklós’s earlier calculation uses a Poisson ancestral prior and retains the TKF91 transition process on the descendant branches. It calculates the related-pair probability for finite elapsed time, but its equilibrium is still geometric. The related repository draft for **hein2000.8** supplies a binomial stationary law and exact pair likelihood using whole-sequence replacement. That is a separate model construction with a finite capacity and a different insertion mechanism. [Miklós, pp. 80–84, §§1, 3–5](https://doi.org/10.1016/S0166-218X(02)00286-X), [prior repository PR #257](https://github.com/vltanh/phylogenetics-open-questions/pull/257).

GeoPIP conditions on a random count of segments and their rate categories. A stationary word length conditional on those variables is Poisson with a sum of category-specific means, so averaging gives a mixed-Poisson law. This allows overdispersion. In the two-tip model the count and categories are shared, so the unconditional null of independently sampled words would have to draw them independently for each word. A pooled histogram over all proteins in a genome also differs from the length law of one homologous family. The replacement addresses the geometric shape objection at the model level. The cited results leave comparisons of false-positive rates and power for Hein et al.’s globin example open. [Zhai and Bouchard-Côté, pp. 700–701, eq. (3) and discussion following Proposition 1](https://doi.org/10.1093/sysbio/syx033), [Zhang, pp. 107–108 and Fig. 1](https://www.umich.edu/~zhanglab/publications/1996-2001/Zhang_2000_TIG_16_107.pdf).
