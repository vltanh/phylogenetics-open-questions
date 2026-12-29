# Verification record

## Mathematical review

- The published Algorithm 2 image and PDF were independently checked against all three branches, including the incompatible three-profile tie case.
- The positive rooted LSA realization was checked using a rational 2/3, 3/4 root split and an exact root-marginal identity.
- Independent literal rooted-state enumeration confirmed the witness's full binary distribution, all six correlations and the wrong singleton output.
- The complete positive four-cycle region and the infinite strict-failure family were independently checked algebraically.
- The repair retains an inconclusive outcome and limits tree recovery to the actual-tree promise. No global network or ILS guarantee is claimed.
- The mathematical review covers the extrema error estimates, logarithm comparisons, finite sums and DNA kernel identities.

## Exact executable checks

The exact rational checks pass. The scripts and their JSON outputs separate the finite examples from the general mathematical statements.

- `checks/verify.py` tests literal CFN laws, the symmetric phase classification, projection of the complete JC site law and deterministic perturbations.
- `checks/verify_dna.py` tests K3 lumping, root pushforwards, JC pair kernels, character fidelities, composition, mixtures and mismatch probabilities.
- `checks/verify_parity.py` tests fourth moments and perturbations of the pair and parity frequencies.
- `checks/verify_collision.py` enumerates rooted laws, pair cells and displayed splits. The pairwise witnesses agree on every two-leaf marginal and disagree on the fourth moment.
- `checks/verify_full_collision.py` tests the triangle factorization, positive-star construction, leaf exchange, direct rooted enumeration and finite alignment likelihoods.

The source checks validate the comparator inventory, target signatures, supporting lemmas, dependency pins and metadata schema. Challenge placeholders designate the independent targets.

## Exact formal boundary

The proof sources cover the literal finite CFN law, its positive rooted realization identity, all pair correlations and products, source decision comparisons, deterministic repair bounds, conditional finite six/seven-event risk transfers, DNA kernel/distance identities, literal triangle laws, an exact pairwise-summary collision, fourth-moment separation, calibrated parity bounds, the exact star criterion, positive full-CFN-law collision family, finite alignment likelihood equality and finite common-law error lower bound.

The finite risk transfer takes coordinate tail inequalities as hypotheses. Hoeffding's theorem, arbitrary graph-indexed probability transport, common-subtree attachment, random-seed probability spaces, iid product normalization, asymptotic convergence, Python runtime and interpretation of the source's global claims lie outside the formalization.

## Lean verification

**AI reviewed and Lean verified.** The pinned Lake build passes. The transitive axiom audit of the library and Solution found no dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The catalogue answer remains **Partial**. Generic identifiability, unrestricted DNA models and reconstruction with incomplete lineage sorting require separate arguments.
