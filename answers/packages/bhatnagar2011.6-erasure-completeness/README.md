# From posterior surveys to independent erasure on trees

Draft answer to [bhatnagar2011.6](../../../questions/bhatnagar2011.6.json). Bhatnagar and Maneva ask whether a finite posterior survey can certify nonreconstruction near a threshold below Kesten–Stigum. Their proposal requires a comparison with independent leaf noise. [Bhatnagar and Maneva, Section 3.3, p. 866](https://doi.org/10.1137/090751244)

The complementary Doeblin coefficient is the least retention of a marked erasure channel from which the finite descendant experiment can be simulated. The posterior expression is convex, so a survey gives a certified upper bound. Conditional on the cutset spins, the descendant channels can be simulated by independent erasure coins and per-vertex stochastic postprocessings. [Makur and Singh, Lemma 1 and Section V](https://arxiv.org/html/2309.08475)

For regular stationary broadcasts, the comparison and a quadratic contraction give a finite survey certificate at every nonreconstructible parameter strictly below Kesten–Stigum. The grid bound gives a sufficient resolution from the finite-depth margin. Critical parameters require a positive robust-erasure cutoff from a separate argument. [Manuscript](docs/paper.pdf)

The exact rational checks verify the simulation on correlated cutset spins and reproduce the hard-constraint binary certificate. The independent checker constructs the grid in channel coordinates and tests the quadratic estimate on finite experiments.

    python3 checks/verify.py
    python3 checks/verify_independent.py

Lean verifies the exact erasure threshold, posterior and survey inequalities, the finite cutset product garbling, rounding and row-error bounds, finite resolution under the supplied recursive error estimate, and the hard-constraint arithmetic. The infinite-tree contraction, derivation of the recursive grid-error estimate and continuity arguments are manuscript results.

    cd lean
    lake build
    lake env lean scripts/Audit.lean

The [standalone archive](submission/palomar-submission.tar.gz) contains the manuscript, checks and the pinned Lean project. The [statement map](lean/palomar/ErasureCompleteness/formalization.yaml) records theorem scope.

Nayantara Bhatnagar and Elitza Maneva posed the question. The-Anh Vu-Le directed the research.
