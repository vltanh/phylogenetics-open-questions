# Credits and verification

Hein, Wiuf, Knudsen, Møller and Wibling posed the question. Goldman, Thorne and Jones supplied the structural HMM motivation. Van Lieshout's sequential birth–death construction supplies the rate-ratio principle. Munsky and Khammash supply the finite-state projection precedent. The draft and bibliography discuss the different conditional rate constructions of Sammut–Huttley, Holmes, GeoPIP and Challis–Schmidler.

The-Anh Vu-Le directed the project. OpenAI Codex audited the question, repository, prior pull requests and primary literature, then drafted the model, likelihood bound, TeX, rational check and Lean files. An independent Codex agent reviewed the balance, nonexplosion and error arguments.

The reference run checked 8,648 exact rate comparisons, five stationary flux sums and nine short-time pruning comparisons. Tectonic built the PDF. The standalone source archive contains the pinned Lean project and no build outputs. Lean and Comparator compilation were deferred.

## Draft Lean correspondence

- **Theorem 1** has targets for the stationary length slices, insertion and category balance, integrated generator balance, the linear holding-rate envelope, normalization and reversibility of the unrestricted kernels, and the TKF91 birth specialization.
- **Regional rate example** states the exact birth-rate contrast for interior gaps in the two-category example.
- **Theorem 2** has targets for crossing flux, finite pruning equivalence, the error interval and convergence of the error bound.

The unrestricted kernel is represented by the supremum of killed finite-state kernels, the path survival construction used in the paper. Data-structure arithmetic complexity and the optional extra uniformization tail are described in the manuscript. Each theorem proof in the twelve-target Lean draft is unfinished. The Challenge embeds the model definitions, and the Solution imports their matching library copy.
