# A linear-factor approximation for minimum quartet inconsistency

**Claimed answer to the factor-n alternative of `gramm2001.1`.** For a complete unweighted table containing one resolved quartet per four-taxon subset, a deterministic polynomial-time algorithm achieves factor n. For every fixed positive c, it achieves factor cn for sufficiently large n. The constant-factor alternative remains open. This is our unpublished claim; the published rooted-triplet approximation used inside it is credited separately.

The five original research results and all twelve original supporting targets are proved in Lean on the original tree, objective and finite-state tape-machine definitions. The guarantee includes the actual algorithm, its literal input/output encoding and a polynomial step bound. It is a theoretical construction with a large fixed search degree.

[Paper](docs/paper.pdf) · [LaTeX](docs/paper.tex) · [Verification and source report](docs/REPORT.md) · [Credits](docs/CREDITS.md) · [Reproduction](SUBMISSION.md)

| Original result | Lean declaration | Coverage |
| --- | --- | --- |
| Rooted-to-quartet transfer | `anchored_approx` | Actual outgroup preprocessing, supplied-machine calls, quartet scoring and selection |
| Balanced backbone and correction bound | `good_backbone` | Actual labeled-tree DFS geometry, product sampling and executable prediction |
| Weighted local decomposition | `weighted_decomposition` | Actual installation, marker substitution and every request-routing case |
| Rooted linear approximation | `dense_rooted` | Literal profile routing, concrete minimum cuts, local trees, installation and exhaustive candidate selection |
| Arbitrarily small positive linear quartet coefficient | `quartet_linear` | Anchored transfer and actual finite-control treatment of small inputs |

All 17 targets pass the pinned full build and Comparator with con-ron (19,149 declarations), NanoDa and Lean kernels. The exhaustive import-all audit checks 13,566 public/private/generated declarations using only the three standard Lean axioms.

The original 17-target Comparator interface, toolchain and dependency pins are preserved. A reserved local binder was renamed, and a space was added after `≤` before `m`. The unchanged shared definitions are consolidated in `Defs.lean`, with `Models.lean` retaining its import interface, so compiler-generated matchers agree with the independent Challenge. [Original-declaration check](docs/original-fidelity.json).

The algorithm guesses a fixed-size reference subtree and a bounded correction list, computes the induced weighted local triplet problems, solves them by weighted Min-Cut-Split, installs their trees and chooses the candidate with smallest exact input loss. The verified controller retains all candidates instead of applying the optional group-size discard; its guaranteed good candidate still has bounded groups. The proof route and this implementation detail are recorded in the report.

Byrka, Guillemot and Jansson's published weighted `(s−2)` Min-Cut-Split guarantee is a component, proved here together with a concrete residual-flow implementation. It does not by itself establish the factor-n quartet answer. The complementary maximum-agreement PTAS, low-error exact algorithms and weighted consensus results address different guarantees or input models. [Original question](https://doi.org/10.1007/3-540-48194-x_23) · [Published rooted bound](https://doi.org/10.1016/j.dam.2010.03.004).

`python3 -B checks/verify.py` checks 105 decorated trees, 225 rooted-restriction pairs, 1,050 placement cases and 85 solver-oracle cases. These finite tests supplement the proofs. The formal verification and actual independent-kernel receipts are recorded in [checks/kernel-verification.json](checks/kernel-verification.json).
