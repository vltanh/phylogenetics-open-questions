# Source and scope

[C. Randal Linder and Tandy Warnow](https://tandy.cs.illinois.edu/LinderWarnowCRC.pdf#page=22), §1.4.2, pp. 1-22 and 1-23 of the authors' version, define the Jukes–Cantor score as a supremum with substitution probabilities strictly between zero and three quarters. They ask about parameter optimization on a given tree and explicitly consider hardness at four leaves. The [catalogue question](../../../../questions/linder2005.8.json) concerns this fixed-topology optimization. The open attenuation domain in the [paper](paper.pdf) accounts for both excluded endpoints. The closed cube and the domain allowing zero lengths provide separate attainment tests.

[Steel, 1994](https://doi.org/10.1093/sysbio/43.4.560), Eq. (1) and pp. 562–564, gives a prescribed Cavender–Farris tree with distinct global maximizers. A multiplicity example does not settle the bit complexity of computing a global optimum. [Sainudiin and Yoshida](https://doi.org/10.1017/CBO9780511610684.024), §§20.3 and 20.4, and [Sainudiin](https://hdl.handle.net/1813/32255), §5.3 and Table 2, use rigorous interval techniques on supplied boxes. [Chor, Hendy and Snir](https://doi.org/10.1093/molbev/msj069) analyze clocked Jukes–Cantor triplets. [Hoşten, Khetan and Sturmfels](https://arxiv.org/abs/math/0408270) study polynomial likelihood equations more generally.

## Mathematical ingredients

The component sampling and point representation use [Basu, Pollack and Roy](https://doi.org/10.1007/3-540-33099-2) and [Basu's survey](https://arxiv.org/pdf/1409.1534#page=22), Theorem 3.6 and the consequence immediately after it. The fixed dimension controls the complexity when a positive rational threshold bounds the degree. For comparing optima, the degrees and number of stationary equations are bounded at fixed leaf count after grouping equality classes. The argument allows positive-dimensional stationary sets and strict sign conditions.

[Matveev, 2000](https://www.mathnet.ru/eng/im314), Corollary 2.3 and the replacement by the maximum absolute integer coefficient, give separation for nonzero logarithm sums. This applies to dependent logarithms. It permits tied likelihoods to be identified with bounded precision, even though expanding a product with binary exponents can take exponential space. The [proof map](FORMALIZATION.md) describes the finite hypotheses used for the comparison and path arguments.

## Growing trees

[Foroughmand-Araabi and Goliaei](https://arxiv.org/abs/2611.15784v1), Theorem 2 and Corollary 9, address approximation with explicit data. Their guarantees concern negative log likelihood and a related loss, with a randomized hardness result for fully polynomial approximation in the binary model. The existential real formulation here asks for exact feasibility and allows binary counts and alphabet size. Finding the sharp complexity of the growing-tree Jukes–Cantor case and assessing the cost of exact component sampling on practical instances remain open.
