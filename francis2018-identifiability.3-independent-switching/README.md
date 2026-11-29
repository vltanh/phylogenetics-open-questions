# Independent switching and the half-rate boundary

Question: [`francis2018-identifiability.3`](../questions.tsv), the independent reticulation-switching extension proposed by Francis and Moulton (2018).

## Result

For finite symmetric hidden Markov models started in the uniform law, an invertible transition matrix and pairwise distinct emission distributions determine the entire model from the distributions of all finite observed words, up to a hidden-state permutation. Both competing models must satisfy nonsingularity and emission separation; arbitrary singular or duplicate-emission refinements are outside this comparison. The number of hidden states is determined too. The emissions need not be linearly independent; irreducibility and aperiodicity are not assumed.

For independent binary switches with heterogeneous rates, the transition matrix is invertible **exactly when no rate is one half**. We give its explicit inverse. Consequently, away from those half rates, the observed word law identifies the hidden emission/transition representation and the number of switching coordinates, even when that number is not fixed beforehand.

At a half rate, the corresponding coordinate is freshly resampled at each site. Removing it and averaging its paired emission rows preserves every word probability. For the two-state binary model, the complete observational fibre is a fixed-sum line segment. Two explicit positive, separated examples have identical laws without an emission-preserving state permutation.

## Relation to the original question

Francis and Moulton prove network identification for tree-child networks with a fixed reticulation number and a common sufficiently small switching rate. Their discussion asks for independent reticulation rates. The present HMM result supplies a route to all heterogeneous rates other than one half, with unknown reticulation number and with endpoint rates included at the level of the population law.

The network consequence uses the source's **embedded X-trees, including degree-two vertices**, a fixed known mutation parameter, and its published graph reconstruction results. Those external graph and tree-emission facts are not formalized here. The main Lean result uses actual HMM word probabilities and proves reachability from distinct emissions; it does not assume the identifiability or spanning conclusion. The paper carefully labels the network bridge and does not identify individual rates with named reticulation vertices.

General full-rank ergodic HMM identification with distinct emissions is already known from Alexandrovich, Holzmann and Leister (2016). This package gives a direct symmetric proof, an application to the independent-switching question, and an exact singular-boundary analysis. It does not claim the first general HMM identification theorem. The examples at a half rate concern unrestricted HMM emissions; they do not prove nonidentifiability inside every phylogenetic emission family.

## Contents and statement alignment

- `docs/paper.tex`: manuscript and full mathematical proofs.
- `lean/IndependentSwitching/Defs.lean`: ordinary stochastic-model and word-probability definitions.
- `Spanning.lean`: diagonal interpolation and full word-vector span.
- `Words.lean`: observable Gram, central-symbol and transition identities.
- `Identifiability.lean`: hidden-state equivalence, state count and a finite distinguishing word.
- `Kernel.lean`: exact inverse and singularity boundary for independent switches.
- `Lumping.lean`: fresh-coordinate averaging and complete binary half-rate fibres.
- `lean/palomar/IndependentSwitching/`: independent Challenge, Solution, comparator configuration and submission metadata.
- `checks/verify.py`: independent exact-rational finite examples and source/statement checks.
- `checks/VERIFICATION.md`: precise validation status and remaining verification steps.

| Manuscript statement | Lean declaration |
|---|---|
| Theorem 1, symmetric HMM identification | `hmm_identifiable` |
| Corollary 2, order and finite separation | `state_count_identifiable`, `finite_word_witness` |
| Theorem 3, exact switching rank boundary | `inverseSwitchingKernel_mul`, `switchingKernel_injective_iff` |
| Theorem 4, heterogeneous switching | `independent_switching_identifiable` |
| Theorem 5, fresh-coordinate averaging | `fresh_coordinate_lumping` |
| Theorem 6, binary fibres and explicit obstruction | `binary_fair_fibre`, `binary_fibre_interval`, `fair_examples_same_word_law`, `fair_examples_separated`, `fair_examples_not_emission_isomorphic` |

## Verification status

**Manually reviewed Lean draft; not compiled or kernel checked.** The request explicitly allowed no compilation. The proof library and Solution contain no `sorry`, `admit` or new axioms; the independent Challenge intentionally contains theorem holes. The mathematical argument and paper/code statement alignment have been reviewed, and the independent rational checks run separately from Lean. API names were inspected in the pinned Mathlib source. These checks cannot establish that Lean elaborates successfully.

Run the lightweight checks from this directory:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
```

The project pins Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. A future kernel/comparator validation can run from `lean/` using the supplied Lake and comparator configuration. The package is prepared for submission; it has not been submitted to Palomar and has no external endorsement.

## Practical limits

The results concern equality of population laws. Frozen or periodic endpoint chains need not permit consistent recovery from one long alignment. No finite-block bound against arbitrarily larger state spaces, numerical stability guarantee or statistical sample-complexity claim is made. Spectral reconstruction in the manuscript is an exact-arithmetic extraction of the proof once a full finite word frame is available.

## Submission archive

[`submission.zip`](submission.zip) contains the manuscript PDF and source, the
pinned Lean project, Palomar Challenge/Solution/configuration/metadata, checks,
license and per-file SHA-256 manifest. Its checksum is in
[`submission.sha256`](submission.sha256). This is a prepared review package;
Palomar submission and kernel/comparator acceptance have not occurred.
