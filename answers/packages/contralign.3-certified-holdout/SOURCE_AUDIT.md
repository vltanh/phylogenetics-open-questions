# Sources for contralign.3

- Do, Gross and Batzoglou, RECOMB 2006, §3.1, pp. 167–168, choose 20% of
  training alignments for holdout and use standard L-BFGS inside a
  golden-section search for each new feature-group regularizer. Only
  matched core positions are labeled. Gaps and unannotated regions are
  missing data. The search uses held-out conditional log-likelihood.
  Section 4, p. 172 identifies the nested optimization cost and proposes
  perceptron learning as a possible scalable alternative. [Original paper](https://doi.org/10.1007/11732990_15)
- Do, Foo and Ng, NeurIPS 2007, §§3–5, differentiate the stationary-point
  equation and use conjugate gradients to compute the holdout hypergradient.
  The paper's biological experiment is RNA secondary structure prediction
  using CONTRAfold. CONTRAlign 2.01 enables the corresponding gradient-based
  hyperparameter mode in src/Config.hpp lines 66–81 and calls it from
  src/OptimizationWrapper.ipp lines 225–273. The actual outer method is in
  src/OuterOptimizationWrapper.ipp lines 33–115. Its inner likelihood
  optimization still uses L-BFGS at src/OptimizationWrapper.ipp lines
  123–127. The archive's SHA-256 is
  7ddaf41601ebf1e3867b30c05406d3e0ae9ea30cd3055f7118a2440251137211.
  [Proceedings](https://papers.nips.cc/paper_files/paper/2007/file/851ddf5058cf22df63d3344ad89919cf-Paper.pdf), [Release source](https://contra.stanford.edu/contralign/contralign_v2_01.tar.gz)
- Do's thesis §3.4, p. 45 repeats the pair-alignment scalability question
  and points to Chapter 7 on convex proximal online and batch training.
  The algorithms change how a supervised training problem is optimized.
  Chapter 7 §7.5 treats binary classification, RNA folding and web ranking
  experiments. It does not provide comparative CONTRAlign training times.
  [Author thesis](https://ai.stanford.edu/~chuongdo/papers/thesis_1_sided.pdf)
- Collins, EMNLP 2002, supplies the classical structured perceptron and
  mistake bound for margin-separable structured examples. Chang, Upadhyay,
  Kundu and Roth, AAAI 2015, reuse and certify cached decoding solutions
  in structural training, including a structured perceptron experiment.
  These train prediction rules using decoding. Here the objective is
  conditional log-likelihood, with the partition summed over all paths
  compatible with a partial reference. [Collins](https://aclanthology.org/W02-1001/), [Amortized inference](https://ojs.aaai.org/index.php/AAAI/article/view/9535/9394)
- Shibagaki, Suzuki, Karasuyama and Takeuchi, NeurIPS 2015, §3.1,
  Theorem 1, bound a classifier's inner products along the regularization
  path using a previous approximate optimizer. They use convex binary
  classification training and lower-bound classification error.
  Pedregosa, ICML 2016, §2 and Theorem 1, gives a related residual error
  estimate for strongly convex inner fits when bounding inexact
  hypergradients. The present draft obtains curvature for a potentially
  nonconvex partially annotated loss, restricts it to a ball containing
  all relevant minimizers, and certifies conditional validation loss over
  a box of group penalties. [Regularization path](https://arxiv.org/abs/1502.02344), [Inexact hypergradients](https://proceedings.mlr.press/v48/pedregosa16.html)

The all-state repository searches for contralign.3 and perceptron yielded
no specific prior answer. The research selection note in
answers/packages/szabo2016.1-hd-permutation-tests/RESEARCH_SELECTION.md
screened the question and noted that a generic perceptron theorem alone
would leave the timing question unanswered. The adjacent contralign.2
literature result concerns prediction and probabilistic consistency.
