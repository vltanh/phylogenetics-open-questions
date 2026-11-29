# Sharp tree recovery under edge contraction and gene-tree discordance

[Draft paper](paper.pdf) · [LaTeX source](paper.tex) · [Checked Lean development](Discordance.lean)

The [source manuscript](independent-coverage/paper.pdf), *The last covered triple determines phylogenetic decisiveness*, assumes exact locus restrictions of a shared tree and asks how within-locus edge collapse and true gene-tree discordance affect sampling thresholds. This note gives model-specific answers for unique refinement and for optimal statistical recovery.

- **Edge contraction.** With all leaves sampled, retain each internal edge of a binary tree independently with probability $s$ at each locus. The chance of a unique common binary refinement after $m$ loci is $[1-(1-s)^m]^{n-3}$. The exact formula gives a discrete Gumbel window.
- **Discordant triplets.** On a known backbone, independently change the local gene topology of each of $r$ pendant triplets. The correct type has probability $a>1/3$ and each alternative has probability $b=(1-a)/2$. Sample local taxa with probability $p$, retain the local resolving edge with probability $s$, and always observe an outgroup. With $q=p^3s$, the whole-tree threshold has leading term $\log(r)/I$, where $I=-\log[1-q(\sqrt a-\sqrt b)^2]$. The paper derives the single-site error prefactor, the $\log\log r$ displacement and the limiting minimax success probability.
- **Multispecies coalescent.** If the triplets sit on stems and backbone branches of length at least $L_r$, with fixed short internal triplet branches, the same statistical window holds when $rm e^{-L_r}\to0$. This covers a family of ordinary coalescent trees. Arbitrary branch lengths and unknown backbone structure remain open.

## Verification

From this directory, with the pinned Lean toolchain and Python 3.9 or later,

~~~~sh
lake exe cache get
lake build
python verify.py
~~~~

Lean sums the exact independent contraction law, proves the appropriate power limit, establishes local likelihood factorization and plurality optimality, and proves the $Z^m$ finite pairwise error bound for the actual ternary channel. It checks how the single-site exponent and prefactor give a product recovery limit, and how a uniformly small coupling error transfers that limit. The split criteria take completeness and single-edge alternatives as hypotheses. The paper supplies their tree interpretation, the Fourier argument for the sharp prefactor, and the coalescent coupling.

The [checker](verify.py) enumerates all binary tree topologies through six leaves, every subset of their interior splits, and all report words through five loci. It also evaluates the sharp error formula at 50, 100 and 200 loci. Run `pdflatex -halt-on-error paper.tex` twice to build the PDF.
