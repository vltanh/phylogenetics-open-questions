# Certified five-leaf CFN likelihood regions

Partial answer to `mossel2006.2`. For the equal mixture of Figure 3's trees with cherries 12 and 45, and 15 and 24, the draft certifies two explicit open boxes of generating probabilities. Every branch varies independently, with the fitted candidate branches unrestricted throughout the closed cube $[0,1/2]^7$.

| Region | Center and allowed variation | Optimized likelihood comparison |
| --- | --- | --- |
| Inclusion | Both generators have pendants $0.01$ and internals $0.1$. Perturb each coordinate within relative radius $1/425$. | Both generators strictly beat all 13 other topologies. |
| Exclusion | Generators have respectively $(.025,.475,.49,.025,.475,.005,.005)$ and $(.475,.025,.49,.475,.025,.005,.005)$, in pendant order 1–5 and then the two cherry edges. Perturb each coordinate within relative radius $1/800$. | The competitor with cherries 14 and 25 strictly beats both generators. |

The [paper](docs/paper.pdf) and [TeX source](docs/paper.tex) give the proof. The coefficients are branch **probabilities**, not continuous-time branch lengths. The likelihood is the expected log likelihood under the generating mixture, optimized independently on each fitted topology. The source's open-parameter supremum equals the closed-cube maximum. The first region gives the local-chain bottleneck using the source's conductance lemma and regular priors.

An exact decision procedure handles any rational generating probabilities with positive pattern support. Rational expected log likelihood comparisons become polynomial product comparisons, which real quantifier elimination decides including ties. This is a pointwise decision result, not an efficient general solver or an explicit boundary in the full real parameter space.

## Source comparison

Mossel and Vigoda, *Limitations of Markov chain Monte Carlo algorithms for Bayesian inference of phylogeny*, Section 1.1, Figure 3 and the first question after Remark 2, pp. 2217–2220, specify the CFN model and the two prescribed generating topologies. Lemmas 21–22 transfer a strict likelihood gap to a posterior bottleneck for the local moves. Their 2005 Science paper, Figures 1–2, supplies numerical likelihood illustrations along its length family. The certificate here compares the entire probability cube on every competitor and permits all 14 generating coordinates to vary. [Annals paper](https://doi.org/10.1214/105051600000000538) · [Science paper](https://doi.org/10.1126/science.1115493)

Matsen, Mossel and Steel, *Mixed-up trees*, Proposition 9, give convex interpolation on the full edge cube for a fixed tree. The local box inequalities use that interpolation together with rational logarithm bounds. Kosta and Kubjas optimize over semialgebraic boundary pieces for an observed-count CFN likelihood in Section 4 and Example 5 (tripod); that does not supply these two-mixture topology comparisons. Matsen and Steel's exact mimicking result mixes branch vectors on a single topology. The question here fixes two distinct topologies and compares optimized single-topology likelihoods. [Matsen–Mossel–Steel](https://doi.org/10.1007/s11538-007-9293-y) · [Kosta–Kubjas](https://doi.org/10.1007/s11538-018-0523-2) · [Matsen–Steel](https://arxiv.org/abs/0704.2260)

The repository and all PR states were searched on 3 December 2026 by stable ID, paper title and authors. PR 60 concerns parallel tempering and uses the published asymptotic gap. PR 990 concerns a different question about integration of posterior probabilities. Primary literature searches found no exact treatment of the two specified probability regions or a full continuous classification. [PR 60](https://github.com/vltanh/phylogenetics-open-questions/pull/60) · [PR 990](https://github.com/vltanh/phylogenetics-open-questions/pull/990)

## Reproduce

Run `python3 checks/verify.py`. The certificate checker uses only Python standard-library integer and rational arithmetic. It checks the 15-topology probability model against direct edge-flip convolution, verifies the symmetry orbits, replays all 16,128 boxes, and checks the perturbation inequalities. The digits in the five certificate trees are prefix encodings. A digit 0–6 splits one coordinate and 7 marks a box whose upper bound is checked. No numerical optimizer is needed for replay.

The [Lean draft](lean/MixtureRegions/Main.lean) contains seven unfinished theorem bodies covering Fourier inversion, the tangent bound, both center comparisons, both open boxes and the polynomial separator. The finite certificates are checked in Python and are not yet imported into Lean. Quantifier elimination and the cited Markov-chain corollary are outside the draft. No Lean build or Comparator has been run. The [Palomar source archive](submission/palomar-submission.tar.gz) includes the pinned project and the certificate trees.

Elchanan Mossel and Eric Vigoda posed the question and gave the original asymptotic result. The-Anh Vu-Le directed the investigation. OpenAI Codex derived and checked the certificates and compiled the TeX manuscript.
