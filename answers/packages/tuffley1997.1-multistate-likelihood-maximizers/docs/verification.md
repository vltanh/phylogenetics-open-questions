# Verification receipt

Verified on **29 November 2026**, using Lean and Mathlib **v4.37.0-rc1**.

- [Successful CI job](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46270754720/job/141370895002)
- [Verified commit](https://github.com/vltanh/phylogenetics-open-questions/commit/238630ec864e5abe4409e6590c746c897ccb7c2f)
- Workflow: `Parallel theory proofs`, run 4, job `MultistateLikelihood`.

| Check | Result |
| --- | --- |
| Proof library and standalone Palomar modules | Build passed |
| Axiom audit | All 61 library/Solution declarations use only `propext`, `Classical.choice`, `Quot.sound` |
| Comparator statement and definition comparison | All four target statements and their concrete definition dependencies matched |
| NanoDa independent kernel | Accepted the solution |
| Lean default kernel | Accepted the solution |
| Exact rational checks | 2,973 likelihood/classification checks and 21 continuum points passed |
| Metadata | Validated against the official `formalization.yaml` v0.4 JSON schema |

The four compared statements, in namespace `MultistateLikelihoodChallenge`, are
`likelihood_le_maximum`, `likelihood_eq_maximum_iff`,
`maximumLikelihood_attained`, and `global_maximizer_iff`.
The axiom audit covers the whole proof library, including the local transition
kernel identity. Only the standalone Challenge has intentional proof placeholders.

## Source identity

These SHA-256 hashes identify the verified mathematical source. Subsequent
manuscript/metadata updates and removal of temporary diagnostics do not alter it.

| File | SHA-256 |
| --- | --- |
| `lean/MultistateLikelihood/Forest.lean` | `9d6201cf3e8f0439e365417dde4dbf35215a63c4f68ef1bd0818ffb863b11462` |
| `lean/MultistateLikelihood/Mixture.lean` | `137b2233a6b10444da4ba3378023bf8733097b9b845a9cb3f190a7ca2e7121a1` |
| `lean/MultistateLikelihood/Main.lean` | `4aff33996b0e8018e6270209c6b29faaee67e071f69e1a8e4101a7c6316eda68` |
| `lean/palomar/MultistateLikelihood/Challenge.lean` | `9e5e39f45c813c415baa736223b8cef1bb704d6fc898684041351c53b9d273de` |
| `lean/palomar/MultistateLikelihood/Solution.lean` | `7969438087bad2f167d75d69b99292ff4d9fd8cc73888ba1821fd197880e1a23` |

## Scope of the verification

The formal theorem uses the explicit independent-cut, uniform-component-colour
law on actual graph components. The published whole-tree Markov/random-cluster
equivalence and the known parsimony interpretation are cited background, not
unproved formal axioms. Kernel verification certifies the formal statements;
independent specialist assessment of novelty and interpretation remains open.
