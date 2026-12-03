# Constrained BNNI for ASTRID and hardness of exact optimization

The draft proposes a resolution of `liu2022.5` for the original full-taxon unrooted backbone constraint. It specifies a feasible FastME-style BNNI procedure. Mark the original backbone edges in a binary refinement and skip them as move centers. This retains exactly the allowed NNI neighborhood, whose connected graph factors over the original vertices. A relative move tolerance gives a polynomial-time local guarantee. With a consistent NJst-J seed, the BME improvement step preserves consistency for complete true gene trees under the multispecies coalescent and a valid backbone.

Exact optimization is NP-complete even with maximum backbone degree four and a dissimilarity given by an explicit list of complete binary gene trees. The reduction gives a polynomially bounded integer MaxCut instance and realizes its distance entries up to a common translation and positive rescaling by an explicit average of unweighted internode distances.

- [Draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Reference constrained BNNI](checks/constrained_bme.py) and [finite checks](checks/verify.py)
- [Lean statements](lean/ConstrainedBME/Main.lean), [definitions](lean/ConstrainedBME/Defs.lean), and [standalone Palomar source archive](submission.zip)
- [Source and prior-work log](RESEARCH.md)

From the repository root, run `python3 answers/packages/liu2022.5-constrained-bme/checks/verify.py`. The check runs 400 exact NNI deltas and protected-split comparisons, 5,400 score comparisons for all three- and four-vertex simple graphs and all block assignments, and 21 tests of the signed internode-matrix representation. It also checks a complete 56-tree affine relabeling orbit on eight taxa and one explicit replacement.

Lean compilation and Comparator execution were deferred. The draft gives the model and eight named statements. The NNI delta proof is written in Lean source. Seven proof holes remain in Main and Solution. The exact reduction theorem states polynomial output size and the decision equivalence, with the constructive complexity analysis on paper. The MSC corollary uses cited population additivity and seed consistency, and Lean states the probability bound that combines those events.

The package contains a reference implementation of protected BNNI. Production FastME integration, benchmark measurements and unrestricted strict-descent convergence bounds remain open. Baqiao Liu and Tandy Warnow posed the question. The-Anh Vu-Le directed the research, and OpenAI Codex drafted the mathematics, implementation, manuscript, and Lean statements.
