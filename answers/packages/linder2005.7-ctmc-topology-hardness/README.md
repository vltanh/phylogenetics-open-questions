# Maximum-likelihood topology search beyond Jukes–Cantor

The draft proposes a resolution of `linder2005.7` for common-mechanism likelihood. The reduction works for jointly fitted GTR and other subfamilies containing the short equal-rates witness, for the full general Markov model, and for every fixed positive stationary generator, with a uniform or nonuniform stationary distribution. Each extension allows a strict clock when the reference model permits the short ultrametric branch times. For a uniform or rational fixed stationary reference mass it gives a rational likelihood-threshold decision reduction.

Balanced constant columns control the determinant of each pair table. A competitive edge matrix is close to a permutation. After relabeling hidden vertices, all off-diagonal transition probabilities are small while the observable likelihood stays the same. The resulting likelihood sandwich transfers a binary parsimony gap to topology search. An additive or a normalized excess-loss approximation guarantee is also hard; the proof makes no constant-factor claim for the ordinary unnormalized negative log likelihood.

- [Draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Finite rational checks](checks/verify.py) and [source and prior-work log](RESEARCH.md)
- [Draft Lean statements](lean/LikelihoodPadding/Main.lean), [definitions](lean/LikelihoodPadding/Defs.lean), and [standalone Palomar source archive](submission.zip)

From the repository root run `python3 answers/packages/linder2005.7-ctmc-topology-hardness/checks/verify.py`. The verifier checks 144 pair determinants, 2,824 finite pattern upper bounds and the gauge equality in two through four states, including stationary nonuniform examples. It also checks explicit rational lower likelihood witnesses in each alphabet size.

Lean compilation and Comparator were deferred. Main and Solution contain seven proof holes. The state-distribution, site-factorization, relative padding, and threshold definitions and statements are in the draft. The external parsimony theorem, tree geometry and final polynomial-time interpretation are established or cited in the paper.

C. Randal Linder and Tandy Warnow posed the question. The-Anh Vu-Le directed the research. OpenAI Codex drafted the proof, reference checks, manuscript, and Lean package.
