# Adaptive mutation sizes and the late-stage likelihood slowdown

Partial outcome for **brauer2002.2**. Brauer et al. propose using observed likelihood gains to shrink branch-length mutation effects near an optimum. Fixed-shape gamma mutations, tuning the choice of operators, and tightening a branch optimizer's tolerance are distinct operations in GARLI. This package studies the size of the mutation itself. [Original formulation, p. 1724](https://doi.org/10.1093/oxfordjournals.molbev.a003994) · [GARLI branch mutation at the 2.1 pin](https://github.com/zwickl/garli/blob/14a9df6ff215d3248076737cd00f538bdd8502c4/garli/tags/2.1-release/src/tree.cpp#L655-L675) · [Catalogue outcome for neighboring question .1](https://github.com/vltanh/phylogenetics-open-questions/pull/1072)

- Near a nondegenerate optimum on a fixed topology, independently perturbing at least \(b\) log-length coordinates with bounded densities requires \(\Omega(\epsilon^{-b/2})\) trials in expectation to reach a log-likelihood gap of \(\epsilon\). Perturbing all free coordinates with a fixed positive continuous density gives matching order for parents in a compact subset. Independent fixed-shape gamma length multipliers fit the model.
- Paired mutations along each branch give a score-only radius update. An unsuccessful batch certifies a gap bound from the current radius and local curvature constants. The mutation size tracks the square root of the likelihood gap up to constants after the first failure, and the method certifies \(\epsilon\) in logarithmically many batches. The paper relates this construction to sufficient-decrease direct search and to success-based Gaussian evolution strategies. [Konečný–Richtárik, Algorithm 1 and Theorem 13](https://arxiv.org/abs/1410.0390) · [Akimoto et al., Theorem 4.11](https://doi.org/10.1137/20M1373815)
- Finite correctly specified CFN alignments supply actual instances with positive-definite likelihood information and all branch lengths free. The construction uses full rank of the pair-path incidence map.

These results concern local branch-length refinement on a fixed topology. They leave empirical population runtimes, boundary modes and recombination or topology changes outside the proof.

## Paper and checks

- [PDF](docs/paper.pdf) and [TeX](docs/paper.tex).
- Run the [check script](checks/finite_check.py) using Python 3. The script obtains exact rational quartet pattern probabilities, pair moments, derivatives and positive information minors. It then compares two gamma block sizes to the adaptive method at the same evaluation count. The simulation is illustrative. A single-coordinate fixed law nearly matches or exceeds the paired method in this example, and a five-coordinate fixed law stalls at a larger gap.

  ~~~sh
  python3 -B checks/finite_check.py
  ~~~

## Draft Lean and Palomar source

The [definitions](lean/BranchMutation/Defs.lean) and [statements](lean/BranchMutation/Main.lean) cover the independent-coordinate probability and survival bounds, the gamma log-density maximum, the score-driven algorithm's gain, radius, certified stopping and progress, and the positive quartet information. The paper derives the two Taylor bounds from the Hessian hypothesis, links the finite quartet formula to log likelihood, and proves the continuous-measure sampling arguments. The Lean draft states the Taylor hypotheses directly and begins the sampling calculation with interval probabilities.

All ten Lean proof bodies are unfinished. The definitions have no placeholders and no axioms were added. Lean v4.37.0-rc1 and Mathlib revision 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 are pinned. Lean and Comparator compilation were deferred. [Standalone Palomar source](palomar-source.zip) · [SHA-256](palomar-source.zip.sha256) · [Statement mapping](lean/palomar/BranchMutation/formalization.yaml)

Brauer and colleagues posed the question. The-Anh Vu-Le directed the research. OpenAI Codex assisted with the proof, independent mathematical review, finite checks and draft Lean.
