# Equal-weights Colless moments

The [manuscript](docs/paper.pdf) gives the exact finite mean and variance for the
Yule and uniform labelled tree models. It proves Gaussian limits with positive
variance for both models and gives an $O(1/n)$ error bound for classification
at one half.

Run `lake build` in `lean/`. The eleven verified [Lean targets](lean/palomar/I2Moments/comparator.json)
cover the finite formulas, the four-leaf bounds, the limiting-centre
separation, and the variance and classification consequences of moment
convergence. The manuscript applies the general fringe-tree limit theorems
to establish that convergence and the Gaussian laws.

The [standalone archive](submission.zip) contains the manuscript and Lean
package. Verify its digest with `sha256sum -c submission.sha256`.
