# Selection and source audit

## Priority

Selected `daskalakis2013.1`, a 2013 question about reconstructing general bounded-edge trees under indels. A polynomial reconstruction theorem for a natural rate class has broader impact than a fixed-topology example. The critical case avoids exponential growth or decay of prefix populations while allowing arbitrary tree height and heterogeneous edge rates.

The repository main tree, the recorded recent PR audit, and the prior indel packages were checked. Existing work on critical **population length-moment identifiability** (`thatte2006.4`, PR #42) concerns a different experiment. The present work uses a single long sequence at each leaf and explicit block statistics. Uniform-cost edit normalization, gaps-as-missing-data likelihood, and prior indel-parsimony reductions were excluded.

## Primary sources inspected

- Daskalakis–Roch, 2013, Section 6 and Lemmas 3.7–3.11: [paper](https://arxiv.org/pdf/1109.5002), [DOI](https://doi.org/10.1214/12-AAP852).
- Ganesh–Zhang, 2019, model and Theorem 2.2, pp. 4–5: [paper](https://arxiv.org/pdf/1811.01121), [DOI](https://doi.org/10.1145/3313276.3316345).
- Andoni–Braverman–Hassidim, length-conditioned `INDEL-REVδ` general-tree result: [paper](https://www.mit.edu/~andoni/papers/phylo.pdf).
- Daskalakis–Mossel–Roch, distorted metrics, Theorem 1 and Corollaries 1–2: [extended abstract](https://faculty.wharton.upenn.edu/wp-content/uploads/2014/07/Phylogenies_without_Branch_Bounds_Contracting_the_Short_Pruning_the_Deep.pdf), [journal DOI](https://doi.org/10.1137/09075576X).
- Mossel, independent older distorted-metric theorem: [preprint](https://arxiv.org/pdf/math/0403508).

The targeted later-source search found no statement of the present unconditioned critical, constant-rate, arbitrary-height polynomial theorem. This is not an exhaustive publication-priority certification. Much of the estimator and the conditional moment method is explicitly credited to the original authors.

## Established mathematical draft

1. Prefix moments on a directed critical indel path remain polynomial in path intensity, even when the tree diameter is linear.
2. A root-prefix availability event handles extinction and short leaf sequences explicitly.
3. Deterministic ancestor intervals sandwich the homologues in each observed block.
4. Conditional block moments yield a uniform **absolute** correlation guarantee; distant pairs cannot spuriously evade the short-distance error test.
5. The existing distorted-distance theorem then reconstructs the unrooted topology.
6. A common stationary eigenfunction extends the proof from binary states to fixed known GTR and related finite-state models.

## Boundaries and parked directions

- Equal insertion/deletion rates are a substantive hypothesis. The unrestricted-rate question is not marked solved.
- Net deletion has a classical collapse obstruction. Without an immortal source, if a common stem of duration `H` has deletion-minus-insertion rate `a>0`, the probability any of `K` initial sites has descendants at its end is at most `K exp(−aH)`. Coupling two different descendant topologies identically above the stem makes all later observations agree on extinction. This gives an exponential root-length barrier at linear height. This is recorded as an illustration of the already-known extinction issue, not claimed as a new separate result.
- A polynomial bound on all accumulated length-scale changes may permit a broader extension, but the empirical normalization and displacement proof have not been completed.
- The polynomial exponents are deliberately loose. Exponential tail bounds could improve them; this was not pursued before securing the complete second-moment proof.
- The continuation constructed actual finite stationary Markov/product marking laws and derived their covariance, fourth moments, zero cross moments and estimator variance. It extended the full risk certificate to history laws with infinite support and history-dependent finite state spaces. The global CTMC-to-observed-state projection, critical prefix moment realization and graph reconstruction bridge remain unfinished. No `sorry` or custom axiom substitutes for them.

## Next concrete gate

Construct the countably supported descriptor law as a pushforward of the critical sequence-valued CTMC, instantiate its convergent prefix/survival moment bounds, and prove the explicit global observed-state projection equality. The finite conditional mean and cross-moment calculation is now complete at source level. Missing prefixes may be padded by their deterministic centers; existing unbounded counts must not be clipped. The finite state-projection route was time-boxed and left at this precise structural interface. Compilation and the published graph bridge remain separate gates.
