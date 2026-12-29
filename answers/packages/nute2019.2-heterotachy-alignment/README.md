# Heterotachy can change alignment odds while preserving triplet marginals

The [draft manuscript](docs/paper.pdf) gives a theoretical partial answer to [nute2019.2](../../../questions/nute2019.2.json). On a fixed quartet with equal-input substitutions, correlated pendant rate mixtures preserve every proper-subset site-pattern distribution while shifting the four-leaf law. The construction holds for any finite alphabet with positive stationary frequencies, including a 20-state alphabet.

On one-residue inputs with a common prior over alignment partitions, the odds of a full homologous column change by its likelihood ratio. In a two-alignment experiment this gives a strict range of priors with opposite outputs under residue-weighted posterior decoding. The manuscript identifies the matching weighted-column objective in BAli-Phy 2.3.8 and gives a lower bound on the expected misclassification cost of fitting the homogeneous model. The analysis is limited to this fixed-tree finite model. The proposed simulation comparison on multiresidue proteins, including selection and broader heterotachy models, remains open.

The [exact check](checks/verify.py) compares the proper subset distributions for alphabets of size two, three, and four, and verifies a 20-state constant-pattern example. For the small alphabets it also checks the weighted decoding reversal and expected loss bound with rational arithmetic.

## Lean and Palomar source

The [standalone Lean project](lean) uses Lean 4.37.0-rc1 and Mathlib pinned to a full commit. The [Palomar source](lean/palomar/HeterotachyAlignment) includes matching challenge and solution signatures and source metadata. The seven proofs in the main module are placeholders. Lean compilation and verification are deferred.

## Credit

Michael Nute, Ehsan Saleh and Tandy Warnow posed the source question. The-Anh Vu-Le directed the research and OpenAI Codex developed the proofs and draft package. The manuscript credits the published equal-input, mixture and posterior-decoding work at its uses.
