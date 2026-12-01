# When restricted alignment equals unrestricted edit distance

A sharp characterization for the adjacent-transposition case of
[`ukkonen1985.1`](https://doi.org/10.1016/S0019-9958(85)80046-2).
The original question for arbitrary substring operations remains **partial**.

Let insertion, deletion, and substitution have uniform nonnegative real costs `I`, `D`, and `S`.
Allow each directed adjacent swap `ab → ba` to have its own nonnegative cost `τ(a,b)`.
Write `θ = min(2S, I+D)`. The complete alphabet-dependent classification is:

| Alphabet | Exact condition for equality on **all finite strings** |
|---|---|
| At most two letters | `2τ(a,b) ≥ θ` for every distinct pair |
| At least three letters | `τ(a,b) ≥ θ` for every distinct pair |

The same conditions characterize whether **every finite unrestricted script** has a restricted
alignment of no greater cost. Empty and singleton alphabets have no distinct-pair conditions.
For a uniform binary swap cost `T`, the condition is `T ≥ min(S,(I+D)/2)`.
Unit costs therefore give equality on binary strings and fail when a third letter is available.
There is no bound on string length, script length, or the number of successive swaps.

## Why the condition is sharp

A swap can be replaced by two substitutions at cost `2S`, or by deleting its first letter and
reinserting it after the second at cost `I+D`. Ordinary alignments compose without increasing
total cost, so dominated swaps can be removed from any script.

On an alphabet with at least three letters, if `τ(a,b) < min(2S,I+D)`, choose a third letter `c`. Then

- `ab → ba → bca` is an unrestricted script of cost `τ(a,b)+I`;
- **every** restricted alignment from `ab` to `bca` costs at least `I+min(2S,I+D)`;
- that restricted lower bound is attained.

The witness is parametric in arbitrary real costs. It is not a search limited to small input sizes:
its existence proves failure of a universal claim, while the positive theorem covers all sizes.

For the binary case, `aab → aba → baa` costs `2τ(a,b)`, while the exact restricted cost is `θ`.
A restricted alignment with a gap must pay both an insertion and a deletion; without gaps it
must substitute both unequal ends. One-swap restricted alignments also need compensating gaps,
so they cannot beat `θ`.

Binary sufficiency retains useful swaps. The proof shows that a restricted alignment can absorb
any subsequent arbitrary-context edit at no greater total cost. The only genuine overlaps of two
swaps repeat a binary letter and use the **same directed cost** twice; two substitutions or an
insertion/deletion pair replace them under `2τ(a,b) ≥ θ`. Explicit induction handles arbitrary
source-deletion runs and arbitrary edit positions. This is a proof for all scripts, not a bounded
comparison of distance tables.

## Relation to the literature

Ukkonen's general question asks which operation sets and costs admit such normalization.
This package classifies the adjacent-transposition extension with uniform ordinary costs,
including arbitrary directed pair-dependent swap costs and every alphabet size. It does **not** classify arbitrary block
operations or letter-dependent insertion/deletion/substitution costs.

The unit-cost witness `CA → ABC` is already documented in
[Zhao and Sahni (2019)](https://doi.org/10.1186/s12859-019-2819-0), and the restricted/full distinction
is explicit in [van der Loo (2014)](https://doi.org/10.32614/RJ-2014-011). We do not claim the witness
as new. The exact parameter classification is the formal target here; its priority remains subject
to further literature review.

Theorem 6 in the [printed Ukkonen paper](https://www.cs.helsinki.fi/u/ukkonen/InfCont85.PDF) asserts
an equality whose hypotheses include unit costs. With that paper's active-suffix definition, the
known witness contradicts the assertion. The manuscript explains this source-audit point and
keeps it separate from the paper's ordinary edit-distance algorithms.

## Paper and proof correspondence

- [Draft paper (PDF)](docs/paper.pdf)
- [LaTeX source](docs/paper.tex)
- [Definitions](lean/EditNormalization/Defs.lean): actual lists, arbitrary-context operations,
  finite scripts, restricted block alignments, and infimum distances.

| Paper result | Lean declaration | Module |
|---|---|---|
| Sharp distance classification | `distances_eq_iff` | [Distances](lean/EditNormalization/Distances.lean) |
| Sharp script-normalization classification | `normalizes_iff` | [Witness](lean/EditNormalization/Witness.lean) |
| Uniform-cost specialization | `uniform_distances_eq_iff` | [Distances](lean/EditNormalization/Distances.lean) |
| Constructive normalization of every script | `script_normalizes` | [Normalization](lean/EditNormalization/Normalization.lean) |
| Composition of ordinary alignments | `Basic.compose` | [Basic](lean/EditNormalization/Basic.lean) |
| All four possible witness cost forms | `witness_costs` | [Witness](lean/EditNormalization/Witness.lean) |
| Exact restricted witness distance | `witness_restrictedDistance` | [Distances](lean/EditNormalization/Distances.lean) |
| An explicit obstruction from any cheap swap | `cheap_swap_obstruction` | [Witness](lean/EditNormalization/Witness.lean) |
| Binary distance and normalization classifications | `binary_distances_eq_iff`, `binary_normalizes_iff` | [BinaryClassification](lean/EditNormalization/BinaryClassification.lean) |
| Uniform binary half-threshold | `binary_uniform_distances_eq_iff` | [BinaryClassification](lean/EditNormalization/BinaryClassification.lean) |
| Exact binary witness distance | `binary_witness_restrictedDistance` | [BinaryClassification](lean/EditNormalization/BinaryClassification.lean) |
| Closure under ordinary target edits | `Restricted.insert_target`, `Restricted.delete_target`, `Restricted.sub_target` | [BinaryOperations](lean/EditNormalization/BinaryOperations.lean) |
| Closure under actual edits and all-script normalization | `Restricted.extend_step`, `Restricted.extend_script`, `binary_normalizes_of_threshold` | [BinaryNormalization](lean/EditNormalization/BinaryNormalization.lean) |

Distances are infima of actual script/alignment costs, not abstract functions assumed to obey
normalization. Nonnegative costs include zero-cost boundary cases. Paid identity substitutions are
allowed in both definitions as harmless redundant operations; free identity columns remain
available. The alphabet hypothesis in Lean, `HasThird`, states exactly that every distinct pair
admits a third letter. `BinaryAlphabet` says that every letter belongs to any given distinct pair.

## Verification

Lean and Mathlib are pinned to `v4.37.0-rc1`.

[CI verification on 2026-11-29](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46279309007/job/141397620845) passed all eight proof-library modules,
the independent Challenge/Solution build, the 29-declaration axiom audit, and all eleven
Comparator targets. Lean's kernel, Nanoda, and con-ron accepted the submission targets.
The audit found only `propext`, `Classical.choice`, and `Quot.sound`.
See the [verification record](docs/verification.md).

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/EditNormalization/comparator.json
cd ..
python3 checks/verify.py
```

The proof library and Solution contain no `sorry`, `admit`, `native_decide`, or added axioms.
Only the eleven unproved Challenge statements have `sorry` placeholders. The audit reports the
axioms of every numbered result. Comparator checks the Challenge/Solution statements in separate
environments, including their identically copied edit and binary-alphabet definitions.

`checks/verify.py` implements the restricted prefix recurrence with exact rational costs and
checks 512 parameter/witness cases against the two proved formulas. These computations are not used
in the proof. The script also exposes the exact finite parameter test `universally_safe` for every alphabet size.

## Palomar package

[`lean/palomar/EditNormalization/`](lean/palomar/EditNormalization/) contains the independent
Challenge, Solution, Comparator configuration, and `formalization.yaml`. The selected project is
`ukkonen1985.1-edit-normalization/lean` in the monorepo and `lean` in the isolated submission
snapshot. All Lean files use module syntax. The repository's root submission tooling exports
this directory as an isolated project for intake.

This package is prepared for submission; it has not been submitted to Palomar by this work.

## What remains open

- Ukkonen's characterization for arbitrary finite substring-operation sets.
- The corresponding exact parameter conditions with letter-dependent ordinary edit costs.
- Priority assessment for the precise parameter classification and independent mathematical review.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI Codex developed the proof, formalization, and draft.
No human line-by-line review or source-author endorsement is claimed. Apache-2.0, as in the
repository's [license](https://github.com/vltanh/phylogenetics-open-questions/blob/main/docs/LICENSE).
