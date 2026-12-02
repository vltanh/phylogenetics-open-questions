# A periodic-tree counterexample to uniform boundary noise

The draft gives a negative answer to `janson2004.4`, posed in Janson and Mossel's §1.2, p. 2635. Fix the positive five-state Potts channel with nontrivial eigenvalue $1/\sqrt{2}$. Every fixed positive boundary signal admits a tree with branching number strictly below two on which all finite antichains retain root information. The tree depends on the chosen noise level. [Original question](https://doi.org/10.1214/009117904000000153)

- [Manuscript TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Exact finite checks](checks/verify.py) and [recorded output](checks/results.json)
- [Pinned standalone Palomar source](palomar-source.zip) and [archive checksum](palomar-source.zip.sha256)
- [Definitions](lean/UniformCutset/Core.lean), [Challenge](lean/palomar/UniformCutset/Challenge.lean), and [Solution](lean/palomar/UniformCutset/Solution.lean)

The proof bounds the two-child variance for differing symmetric inputs and preserves a fourth-moment condition under a hidden output reset. The periodic degree sequence uses that local gain to compensate for one unary level per period. Induction on the finite tree up to an antichain handles mixed depths. All finite observations are channels indexed by their output type, and the draft includes the bridge from finite views to prefix cuts of the infinite tree.

Run `python checks/verify.py` from this directory to replay the finite checks. They check rational Bayes updates, source channel compositions, mixed-depth finite views and phase inequalities. The analytic proof supplies the uniform neighborhood for the gain and the counterexample for arbitrarily strong nontrivial noise.

Thirteen Lean proof bodies remain `sorry`. Lean and Comparator compilation were deferred. The proofs of the moment estimates, the finite-cut bridge, the branching-number criterion, and the total-variation lower bound remain formalization targets. The manuscript uses the strict positivity of the transition kernel and the specific five-state broadcast model.
