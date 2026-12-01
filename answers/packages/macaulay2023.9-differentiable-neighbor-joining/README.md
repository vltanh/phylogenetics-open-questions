# Gradients of finite-temperature neighbor joining at topology changes

Macaulay, Darling and Fourment asked whether a hyperbolic tree decoder can be differentiated for likelihood search and Bayesian inference. Macaulay and Fourment answered the existence question in 2024 using differentiable sorting. This project considers a probability law over ordinary neighbor-joining histories. It computes the directional derivative of a tree score averaged over those histories, including directions that cross a topology boundary. [Original question](https://doi.org/10.1371/journal.pcbi.1011084) · [Published soft-NJ method](https://doi.org/10.1093/bioadv/vbae082) · [Draft paper](paper.pdf) · [LaTeX source](paper.tex)

At each join the decoder samples a cherry with probability proportional to $e^{-\beta Q}$ and applies the usual NJ reduction and limb formulas. One sample gives an unbiased estimate of the gradient of the mean tree score. For a positive likelihood the log marginal gradient is the ratio of the likelihood gradient to the marginal likelihood. The final tie rule gives equal conditional probabilities to all minimizing cherries.

At fixed distances and in any fixed direction, the derivative has the expansion $A+\beta C+o(1)$ as inverse temperature $\beta$ tends to infinity. Here $A$ averages the derivatives of trees reached by greedy NJ. The paper gives a recursion for $C$ in terms of the covariances of score slopes and continuation values at tied joins. When all tied slopes agree, the derivative converges to $A$. At a four-taxon boundary it can instead grow as $\beta/4$ in the four-point gap coordinate.

## Formal results

| Lean source | Checked statement |
| --- | --- |
| [Gradient through actual joins](NJTraceGradient.lean) and [terminal tree likelihoods](TreeLikelihood.lean) | The coordinate, dissimilarity, score, limb and history derivatives agree with differentiating the finite expectation. The branch score can be any differentiable function of all the trace’s edge lengths. |
| [One-history estimator](TraceSampling.lean) and [support](TraceSupport.lean) | The trajectory-score estimator is unbiased, its underlying law has mass one, and the admissible binary agglomeration histories from a valid initial state are exactly the histories of positive probability. |
| [Error bound](HardTrace.lean) and [finite margin](FiniteMargin.lean) | For $k$ joins, at most $B$ nonminimal pairs per greedy state, and gap $\delta$, the error in the probability of any topology event is at most $kB e^{-\beta\delta}$. All fixed inputs admit a positive common margin, including inputs with ties. |
| [Tie asymptotics](TieLimit.lean) and [gradient expansion](WallGradient.lean) | The coefficient $C$ and finite term $A$ describe the full directional derivative at every fixed input. |
| [Quartet boundary law](QuartetLaw.lean) | The positive-temperature quartet law, its logistic transition layer and the limiting scaled derivative $1/4$ follow from the literal six candidate NJ scores. |

## Reproduction

The project uses Lean 4.37.0-rc1 and imports the NJ update and trace definitions from the sibling directory [dodonaphy.1-hyperbolic-decoder-fibres](../macaulay2023.4-hyperbolic-decoder-fibres). From this directory run

~~~sh
lake build
lake env lean Audit.lean
python3 verify.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~

The standard-library [reference decoder](decoder.py) takes hyperboloid spatial coordinates and velocities. Its exact marginalization function and its one-sample likelihood gradient use stationary Jukes–Cantor pruning with a smooth positive transform of the raw NJ lengths. The [checker](verify.py) enumerates all 900 histories and 105 unrooted trees on six taxa, checks random quartet tables analytically, and compares the gradient to symmetric differences at four temperatures. It also compares single-history estimates to an exact five-taxon mean.
