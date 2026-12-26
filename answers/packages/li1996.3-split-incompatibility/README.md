# Recognizing the split-count lower bound for NNI distance

For two unrooted binary trees on the same distinctly labelled leaves, let $k$ count the internal splits in one tree and absent in the other. The draft proves that the NNI distance is $k$ exactly when the bipartite incompatibility graph between the two sets of differing splits has a unique perfect matching. Peeling a target vertex of degree one with its neighbor constructs a shortest sequence when this bound is attained.

Each NNI path of length $L$ gives a uniquely restricted matching of size at least $2k-L$. The proof pairs the first deletions of source-only splits with the last insertions of target-only splits. Maximizing the size of such a matching gives a lower bound. The ordinary maximum matching gives a weaker lower bound that can be computed in polynomial time.

- [Draft paper in TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Independent Python checks](checks/verify.py) enumerate labelled trees, compute distances from explicit NNI moves, check the matching bound, and verify the path returned by peeling. Run the script with the option **--max-leaves 7** to reproduce all 904,285 ordered pairs.
- [Lean definitions](lean/NniCompatibility/Defs.lean) and [draft statements](lean/NniCompatibility/Main.lean). The four library proof bodies are unfinished and the shared definitions have no admissions. Lean compilation and Comparator execution are deferred.
- [Standalone Palomar source archive](submission.zip) and [SHA-256](submission.sha256). The source contains pinned Lean and Mathlib dependencies, comparator configuration and v0.4 metadata.

## Scope and prior work

The result concerns path length in ordinary NNI, with no weights, ranks or restriction on intermediate trees. It certifies equality in the split-count lower bound and strengthens that bound for some other pairs. General constant-factor approximation remains open in this package.

Li, Tromp and Zhang’s Lemma 4 gives a $\log_2 n+O(1)$ approximation by implementing a path within components of unshared edges. It supplies a constant bound when those components have uniformly bounded size. Lemma 3 shows that an unrestricted shortest route can break a shared split. DasGupta et al. prove NP-completeness of the exact threshold problem. Their distance-parameter algorithm, already recorded for robinson1971.2, is exponential in the distance. Weighted subtree-transfer and ranked NNI use other move costs or state spaces. [Li et al. (1996), Lemmas 3–4](https://doi.org/10.1006/jtbi.1996.0188), [DasGupta et al. (2000), Theorem 1](https://doi.org/10.1090/dimacs/055/09), [DasGupta et al. (1999), Theorem 4](https://ir.cwi.nl/pub/1223), [Collienne et al. (2021), ranked NNI](https://doi.org/10.1007/s00285-021-01567-5), [PR #799](https://github.com/vltanh/phylogenetics-open-questions/pull/799).

Collienne and Matsen prove that a weakly RF-monotone NNI path always exists and that a strictly RF-decreasing NNI path need not exist. Their introduction reverses the comparison of the distances. We use $d_{\mathrm{RF}}\le 2d_{\mathrm{NNI}}$, as stated in their Theorem 2 discussion. A general upper bound by a constant times RF would also contradict Li et al.’s $\Omega(n\log n)$ diameter bound. The uniquely restricted matching definition and alternating-cycle characterization are from Golumbic, Hirst and Lewenstein. [Collienne and Matsen (2026), Theorems 1–2](https://doi.org/10.1007/s11538-026-01748-7), [Golumbic et al. (2001), Theorem 2.1](https://doi.org/10.1007/s00453-001-0004-z).

Li, Tromp and Zhang posed the question. The-Anh Vu-Le directed the catalogue project. OpenAI Codex derived the new results and prepared the draft and checks.
