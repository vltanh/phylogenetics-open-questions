# When integrating holding times improves trajectory Metropolis–Hastings

[Miklós, Lunter and Holmes, Discussion p. 537 and Appendix A](https://doi.org/10.1093/molbev/msh043) ask whether working with untimed CTMC trajectories can improve MCMC. The draft gives a two-sided asymptotic variance comparison for untimed path observables. Both chains use the same path proposal. The auxiliary chain proposes the new holding times uniformly and independently and retains the current times upon rejection.

The collapsed chain provides the lower bound. Thinning its individual transitions by computable holding-time density ratios provides the upper bound. This comparison applies directly to the joint auxiliary chain, even when its projected path process is not Markov. A three-state CTMC example gives an arbitrarily large efficiency difference. With the exact conditional distribution as the time proposal the path kernel is the same as the collapsed one.

The draft also bounds the expected refinement work for a streamed, two-sided evaluation of the acceptance probability. With exact prefactors, the bound depends on path length and the largest path-local exit-rate range multiplied by the time horizon. The prototype uses exact rational enclosures, including for an exponential prefactor, and makes decisions with uniform bits or a fixed threshold for reproducible checks. Computational costs for refining the prefactor and bit precision are outside the real-arithmetic bound.

    python checks/verify.py
    python checks/package.py

The checks cover 195 streaming coefficients, 108 exact decisions and 81 finite flow comparisons. Lean v4.37.0-rc1 and Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 are pinned. The Palomar schema is v0.4 at 99c678e569c7c4c0772db297c5ddd5e4c9b6322e with SHA-256 25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce.

[TeX](docs/paper.tex) · [PDF](docs/paper.pdf) · [Theorem map](docs/theorem-map.tsv) · [Palomar source](submission/palomar-source.zip)

Seven draft Lean proofs remain unfinished. The variance bracket uses a generic extended-real variational formulation with the two Dirichlet comparisons supplied as hypotheses. The continuous conditional density and spectral argument are in the paper. Lean and Comparator execution were deferred.

István Miklós, Gerton Lunter and Ian Holmes posed the question and supplied the time integration. The-Anh Vu-Le directed this work for Formal Phylogenetics. OpenAI Codex derived the new bounds and drafted the manuscript, exact checks, and Lean statements.
