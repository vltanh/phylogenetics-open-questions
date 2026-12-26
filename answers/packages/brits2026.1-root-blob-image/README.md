# Exact root-blob images and constructive JC suppression

**Partial answer to `brits2026.1`.** On the root-trapping diamond, the stochastic K2P and K3P images require strictly positive transition entries. Suppression strictly enlarges these models. The edgewise continuous-time K2P image requires v > u². The edgewise continuous-time K3P image is the full strict stochastic K3P region and can exceed the single-edge rate region. JC suppression preserves the model for internally rooted two-exit regions with ordinary single-edge suppression.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. Lean proves the diamond image criteria in Fourier coordinates, internal-edge recovery, the finite JC path lift and its effect on any exterior response. The generator dictionary, graph reduction for arbitrary regions and interpretation of exterior probabilities are manuscript arguments.

The paper is [`docs/paper.pdf`](docs/paper.pdf), with editable source
[`docs/paper.tex`](docs/paper.tex).

## Result

Write a group-based edge by its nontrivial Fourier eigenvalues `(x,y,z)`, all
strictly between zero and one. Its probability row is

```text
(1+x+y+z, 1+x-y-z, 1-x+y-z, 1-x-y+z) / 4.
```

The source's literal stochastic edge domain permits zero transition entries.
K2P imposes `x=z`; JC imposes `x=y=z`. The continuous-time K2P domain additionally
requires `y≥x²`, with edge-specific nonnegative rates.

| Edge model | Exact effective image of the diamond |
|---|---|
| Stochastic K3P | Admissible channels with every transition entry strictly positive |
| Stochastic K2P | The same strict-entry condition, with `x=z` |
| JC | The entire allowed JC edge domain |
| Continuous-time K2P | Exactly `0<x,y<1`, `x=z`, and `y>x²` |

Both sufficiency proofs give explicit rational lifts. They set most edges to a
common JC channel and compensate on one exterior edge using a rigorously bounded
scale factor. Every inheritance probability can be chosen as `1/2` for the lift;
the necessity results allow arbitrary probabilities strictly between zero and one.

The internal edge is observable despite changes in all pendant parameters. For
each nonzero character,

```text
internal_eigenvalue² = q13*q24/(q12*q34).
```

This turns the effective-channel classification into an exact statement about
full quartet distributions, with no fixed-pendant assumption in the obstruction.

## Continuous-time K3P

For a strict target, use the contraction in the paper and cyclically order the amplified triple `(x,y,z)` so that z is minimal. Put `u=(x+y)/(1+z)`. Mixing `(u,uz,z)` and `(uz,u,z)` with first weight `(x-uz)/(u-uz)` realizes the amplified triple. Both ingredients satisfy the edgewise rate inequalities. The remaining JC edges implement the contraction exactly.

The channel `(2/5,2/5,1/10)` violates `z≥xy`. The checker recovers its quartet law by direct pruning of the rate-compatible diamond. Internal-edge recovery rules out a single rate-compatible quartet edge even when pendant parameters vary.

## JC suppression

Give each exit a state, including when an exterior reticulation ignores it. The conditional probability of a fixed leaf pattern given those states can depend on both. Under the uniform root law its expectation is affine in the retained path parameter. The finite-path lift matches that mean exactly.

The stochastic diamond refutes universal equality for K2P and K3P. The JC argument allows connected exteriors under explicit rooting and single-edge suppression hypotheses. Counting boundary vertices alone permits a contraction of degree four. The paper gives an example and leaves more general suppression conventions open.

## Two rational witnesses

Use `JC(1/2)` on all four pendant edges.

- **Literal stochastic K2P/K3P:** internal eigenvalues `(3/5,1/5,3/5)` give the
  admissible probability row `(3/5,1/5,0,1/5)`. The resulting quartet is outside
  the diamond image. This channel also cannot factor into two admissible
  nontrivial channels in the stated strict-eigenvalue domain.
- **Continuous-time K2P:** internal eigenvalues `(1/2,1/4,1/2)` give the strictly
  positive row `(9/16,3/16,1/16,3/16)`. The corresponding finite-time rates have
  one zero rate and one positive rate. The quartet is outside the continuous-time
  K2P diamond image, even though it is inside the larger stochastic diamond image.

The observed quartet distributions themselves have strictly positive probabilities;
their smallest probabilities are `33/20480` and `7/4096`, respectively.

## Precise model boundaries

The source defines its model directly on a **semi-directed** network. The
undirected core edge therefore has one admissible channel; it need not admit a
factorization into two admissible root-arm channels. The accompanying source and
paper distinguish this model from its rooted refinement and prove the obstruction
for the full semi-directed domain. An identity factor used to represent one
unsplit edge is a bookkeeping sentinel, not an allowed zero-length physical edge.

The continuous-time conclusion concerns edgewise K2P generators. It does not
impose a clock, one common generator, or a common rate ratio. Its boundary witness
uses one zero substitution rate; it does not give an obstruction for a target
whose two rates are both strictly positive.

## Verification and handoff

```sh
python checks/verify.py
python lean/scripts/sync_targets.py --check
python lean/scripts/source_audit.py
python checks/package.py
```

The exact checker uses rational arithmetic, independently enumerates undirected
candidate root positions, and computes complete ordinary-state laws by pruning the literal
retained-parent graph. It does not use the effective-channel formula to generate
those ordinary-state laws. See [`VERIFICATION.md`](VERIFICATION.md).

The Challenge imports separate copies of the canonical definition modules. Its theorem signatures agree with those proved by the Solution. Only the Challenge has proof placeholders.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

[Formal coverage](docs/COVERAGE.md) · [Sources](docs/RESEARCH.md) · [Local verification](SUBMISSION.md)

Apache-2.0. See `LICENSE`.
