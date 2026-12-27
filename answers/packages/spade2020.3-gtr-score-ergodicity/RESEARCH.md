# Sources and model assumptions

The assumptions cover the joint proposal and log-length prior in Sections 2.3 and 3.1 of Spade (2020). Section 4.2 reports maximum likelihood estimation during the GTR run. The result covers fixed generators and a chain evaluating the same exact profile likelihood at each endpoint. It does not identify the numerical implementation with that kernel or address estimates depending on chain history.

## Primary literature and source access

1. **Spade (2020)**, *Geometric ergodicity of a Metropolis-Hastings algorithm for Bayesian inference of phylogenetic branch lengths*, Computational Statistics 35, 2043–2076. [Publisher/DOI](https://doi.org/10.1007/s00180-020-00969-1). Sections 2.3 and 3.1 specify the proposal and log-length prior. Section 4.2 describes the GTR experiment. Section 5 states the conjecture.

2. **Spade, Herbei and Kubatko (2015)**, *Geometric ergodicity of a hybrid sampler for Bayesian inference of phylogenetic branch lengths*, Mathematical Biosciences 268, 9–21. [DOI](https://doi.org/10.1016/j.mbs.2015.07.002), [author-uploaded full text](https://www.researchgate.net/publication/280909487_Geometric_Ergodicity_of_a_Hybrid_Sampler_for_Bayesian_Inference_of_Phylogenetic_Branch_Lengths). Section 3 supplies the fixed-topology log-length parameterization and independent normal log-length priors. The discussion explicitly motivates extension to GTR and GTR+I+Gamma. Its hybrid/random-scan sampler is not identified with the 2020 full-update sampler.

3. **Jarner and Hansen (2000)**, *Geometric ergodicity of Metropolis algorithms*, Stochastic Processes and their Applications 85, 341–361. [DOI](https://doi.org/10.1016/S0304-4149(99)00082-4), [publisher](https://www.sciencedirect.com/science/article/pii/S0304414999000824). Theorem 4.3 is the established RWM convergence result applied here.

4. **Johnson and Geyer**, *Variable transformation to obtain geometric ergodicity in the random-walk Metropolis algorithm*. [arXiv:1302.6741](https://arxiv.org/abs/1302.6741), [author-hosted PDF](https://www.stat.umn.edu/geyer/morph/VariableTransformation.pdf). Theorem 1, in the opening pages, explicitly restates Jarner–Hansen Theorem 4.3 for a positive continuously differentiable density, symmetric proposal density bounded away from zero near the origin, superexponential radial log-score, and regular contours. The transformation discussion explains preservation of geometric convergence under a bijection.

5. **Norris (1997)**, *Markov Chains*, Chapter 2. [Author's book page](https://www.statslab.cam.ac.uk/~jrn10/Markov/), [Cambridge](https://www.cambridge.org/core/books/markov-chains/A3F966B10633A32C8F06F37158031739). Standard finite-state generator, stochastic matrix-exponential and derivative facts are used.

6. **Felsenstein (1981)**, *Evolutionary trees from DNA sequences: a maximum likelihood approach*, Journal of Molecular Evolution 17, 368–376. [DOI](https://doi.org/10.1007/BF01734359), [paper PDF](https://gen-files.princeton.edu/sysbio/Felsenstein81.pdf). Background for the finite latent-state product/sum form of the phylogenetic likelihood.

7. [Roberts and Rosenthal (2004), Theorem 9](https://www2.stat.duke.edu/~mukee002/863/lec/robertsrosen.pdf#page=19) gives the geometric drift criterion for a small set used for the profile chain.
