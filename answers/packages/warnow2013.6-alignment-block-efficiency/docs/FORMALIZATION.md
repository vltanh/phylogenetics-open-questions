# Proof map for the quartet comparison

[Paper](paper.pdf) · [Definitions](../lean/BlockInformation/Defs.lean) · [Challenge](../lean/palomar/BlockInformation/Challenge.lean) · [Solution](../lean/palomar/BlockInformation/Solution.lean)

Leaves in Lean start at zero. The parameter $q$ in the pattern laws denotes the internal fidelity $e^{-t}$. The finite identities use rational arithmetic. In the paper the same polynomial identities hold for real fidelities by continuity. The star is $q=1$. The derivative contrast at $t=0$ is the difference of the reset laws at $q=0$ because the unreplaced component is common to both trees.

| Paper | Lean argument | Scope |
| --- | --- | --- |
| (1) and (3) | [Site](../lean/BlockInformation/Site.lean) evaluates the sum of squared contrasts divided by star masses, checks zero row sums and evaluates the trace. | The indicator covariance, whitening and Gaussian information formula are derived in the paper. |
| (4) and Section 5 | [Finite](../lean/BlockInformation/Finite.lean) evaluates site contrasts. [Moments](../lean/BlockInformation/Moments.lean) expands products of centered sums under a product law. [Blocks](../lean/BlockInformation/Blocks.lean) applies these identities to $(C_1-C_4)\cdot(C_2-C_3)$ with the scale $16/(9b)$. | At every positive length the means are $\pm 2(1-q)/3$. The star second moment is $4/3+8/(27b)$ and equals the variance by centering. |
| Theorem 2 and Proposition 3 | [Main](../lean/BlockInformation/Main.lean) proves strict monotonicity of the normal integral, the comparison at $171/208$ and the finite score efficiency. | The central limit arguments and the identification of the limiting accuracies are manuscript proofs. |
| (5) and (6) | [Regret](../lean/BlockInformation/Regret.lean) proves the excess error inequality for positive finite laws swapped by a permutation that negates the score. The limit theorem allows the alphabet to vary. | Apply it to $s=tU_b$. The paper derives (5) by tilting the count law. This gives bounded $BL$ and vanishing $BD$, the moment hypotheses used in Lean. |
| Lemma 1 and Theorem 4 | [Main](../lean/BlockInformation/Main.lean) proves convergence from the product error budget and the finite alignment comparison given the two limits. | Fourier inversion, positive Gaussian overlap and consistency of aligned sampling are manuscript arguments. The product approximation budget in Lemma 1 is unnecessary for Theorem 2. |

At length two the [independent calculation](../checks/verify.py) groups site pairs by the reported counts before squaring the derivative contrast. It checks the information and crossover brackets by rational arithmetic. Its logarithmic checks use finite precision. Neither calculation supplies a Lean premise.

The [axiom audit](../lean/scripts/Audit.lean) checks declarations in the library and Solution. The [configuration](../lean/palomar/BlockInformation/comparator.json) lists the exported targets. Run `python3 lean/scripts/sync_targets.py --check` from the package directory to check the wrappers against their sources.
