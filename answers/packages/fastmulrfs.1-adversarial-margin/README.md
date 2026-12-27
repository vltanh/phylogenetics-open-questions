# FastMulRFS under adversarial duplication and loss

[Conjecture 7](https://doi.org/10.1093/bioinformatics/btaa444) asks whether FastMulRFS is consistent when adversarial gene duplication and loss has sufficiently low probability.

**Claimed resolution of the absolute threshold question.** Fix a seven-taxon topology. For every ε > 0 there is an IID model with adverse probability below ε and a rival tree with strictly greater expected score. The probability of selecting the truth tends to zero as the sample size grows at these fixed parameters. A complete observation displaying the rival has positive probability. Its splits therefore become available to the constrained optimizer with probability tending to one.

The [paper](docs/paper.pdf) treats both rare informative families and repeated species labels. For edge-dependent rates the construction in Theorem 15 works for every filter based on the observed species set that accepts complete families. For C ≥ 10⁶, acceptance has probability at least 1 − 7/C and the accepted adverse probability is at most 4000/C. Under complete coverage the failure persists with unit duplication and loss rates on every edge of an ultrametric tree. The homogeneous acceptance bound is conditional on the survival of the ingroup stem and outgroup. Unconditional acceptance can be very small.

## Sufficient signal

Let p be the probability of a complete family displaying the true tree and q the probability of an incompatible split somewhere in the family. Under IID sampling, p > q implies consistency. For m families the error bound is

$$
\bigl(1-(\sqrt p-\sqrt q)^2\bigr)^m.
$$

The weighted certificate compares each true split's complete compatible witness weight with total adverse weight. A recursion over the species tree gives a sufficient rate region using endpoint probabilities and no-loss generating functions. Its guarantee survives conditioning on any screen accepting all complete histories that satisfy the internal copy cap.

With gene-specific parameters, positive information at each gene can coexist with a positive limiting probability of a profile consisting entirely of stars. Theorem 7 exhibits distinct truths with this common compressed input and zero adverse probability.

## Evidence

The [proof map](docs/AUDIT.md) identifies the finite-law statements and the continuous-time inputs. The [audit](AUDIT.md) gives the commands for the build, kernel replay and numerical checks. See the [question](QUESTION.md), [LaTeX source](docs/paper.tex) and [archive layout](SUBMISSION.md).
