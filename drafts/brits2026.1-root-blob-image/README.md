# Exact root-blob images and constructive JC suppression

**Status: Partial for `brits2026.1`.** The exact image and counterexamples below
are claimed for the displayed binary level-two diamond. An additional constructive
result proves JC equality for every actual root two-blob with two boundary edges.
The broader JC question for arbitrary two-sub-blobs remains open in this package.

This follows the layout of `fischer2025-perfect.3-fixing-taxon-extremum`.
The paper is [`docs/paper.pdf`](docs/paper.pdf), with editable source
[`docs/paper.tex`](docs/paper.tex). The Lean proofs are complete, source-reviewed
drafts; they have not been compiled or kernel checked.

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
| --- | --- |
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

## General JC suppression result

For every actual root two-blob with exactly two boundary edges, suppression
preserves the entire JC leaf-pattern model, at arbitrary network level.
Conditioning on the finite reticulation choices gives path lengths `1≤ℓ≤L`
and positive weights summing to one. For a target channel with strict margin `m`,
choose `t=1−m/[2(L+1)]`, compute `c=Σ w*t^ℓ`, and use the amplifier `target/c`
on one boundary edge. Every other local edge is `JC(t)`. The proof gives
`c>1−m>0`, admissibility, and exact reconstruction.

The finite-path algebra is formalized; the paper's graph application uses the
explicit two-terminal decomposition and the cited attachment-marginal gluing
argument. This covers actual two-blobs with two boundary edges. The source's
wider two-sub-blob definition uses boundary vertices, so that wider class is
not silently included. See the precise boundary in `docs/COVERAGE.md`.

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
whose two rates are both strictly positive. Continuous-time K3P is not classified.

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

The independent Challenge imports only Mathlib and copies the canonical
definitions. The supplied Solution imports the proof library and provides the
same theorem headers. The library and Solution have no proof admissions or
custom axioms. Intentional holes occur only in the independent Challenge.

Future kernel and Comparator replay, **not performed here**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/RootBlobImage/comparator.json
```

[`SUBMISSION.md`](SUBMISSION.md) records the Palomar project paths, dependency pins,
archive and checksums. No Palomar submission or acceptance is claimed.

## Prior work

The audit covered the catalogue, repository history and remote branches, and
all-state pull requests before selection. No existing attempt for `brits2026.1`
was found. Earlier root-blob work in PR #15 uses the multispecies coalescent;
PR #217 concerns powers of one binary transition matrix. These are different
questions and observation models.

The source's closure result, Sullivant's open-model splittability theorem, the
classical K2P embedding criterion, and Kriebel's distinct tree–theta-trinet
collisions are credited. [`docs/RESEARCH.md`](docs/RESEARCH.md) gives precise
references, overlap checks and the remaining scope.

Research and drafting: OpenAI Codex (GPT-6 Astra Pro), directed by The-Anh Vu-Le.
No original-author endorsement or independent human peer review is claimed.
Apache-2.0; see `LICENSE`.
