# Paper–Lean alignment

The target scope is **only `docs/paper.tex`**. Every numbered theorem or proposition maps below to complete uncompiled proof source and the identically stated Challenge/Solution targets. `docs/research-notes.tex` is excluded.

| Paper statement | Proof module | Challenge/Solution targets |
| --- | --- | --- |
| Theorem 2.1: parallel inverses, forests and actual components | `ParallelBridge.lean` | `parallel_forward`, `parallel_reverse`, `parallel_forests`, `parallel_components` |
| Theorem 3.1: serial inverses, reducedness and validity pullback | `SeriesBridge.lean` | `serial_forward`, `serial_reverse`, `serial_valid_equivalence` |
| Theorem 3.2: signature algebra and preservation | `Signatures.lean` | `signature_algebra`, `serial_signature` |
| Proposition 3.3: absence of complete cuts | `ParallelBridge.lean` | `ordinary_atom_no_cut`, `side_atom_no_cut` |
| Theorem 4.1: slots, recovery, injectivity and order | `Assemblies.lean` | `tree_slots`, `graft_recovery`, `graft_injective`, `graft_ordered` |
| Proposition 4.2: forest-pair slot identity | `Assemblies.lean` | `forest_slots` |
| Theorem 5.1: concrete word-fibre bijections and counts | `SerialCounts.lean` | `bracketing_root`, `bracketing_base`, `bracketing_finite`, `bracketing_empty`, `bracketing_cardinality`, `bracketing_cardinality_base` |

All target names are in namespace `BinetCountsChallenge`.

## Exact model boundary

`Net` is the explicit root-component presentation, not an abstract type assumed to have the desired count. `Net.rel` is the full recursively defined directed binet relation. `Valid` combines distinct leaf labels with the minimum-label orientation convention. The graph interpretation of this published grammar is cited background. The independent DAG restriction checker tests that interpretation finitely; it is not a replacement for a graph-level theorem.

Parallel components are proved for actual `Net.rel` and actual atom taxon sets. Serial decoding preserves the actual signature. The serial validity equivalence is explicitly a pullback of validity after decoding; it **does not** claim independent validity of terminal factors. The bracketing recurrence counts actual word-fibre types parameterized by arbitrary finite decoration families; it **does not** identify those families with all network-profile fibres. Forest-pair slot counts are counts of actual positions; no total forest-family count is inferred.

## Review performed and not performed

The theorem-free definitions in Challenge are copied verbatim from the source modules by `lean/scripts/sync_challenge_defs.py`; generated target declarations are shared between Challenge and Solution. The static package audit checks their equality, expected holes only in Challenge, absence of new axioms, and alignment with the comparator list. Agents reviewed the mathematical arguments, recursive inverses and selected Mathlib API uses.

Lean compilation, elaboration, kernel acceptance, the Palomar comparator and the runtime `#print axioms` audit were **not run**. `status: proved` entries in the metadata denote complete proof-source drafts only, as their notes specify; they must not be reported as kernel-verified results.

## Independent final review

A separate research agent reviewed the complete `SerialCounts.lean`, the actual grammar in `Defs.lean`, the wrapper statements and the paper. It found no mathematical flaw or circular counting assumption: `RootChoices` uses the actual nonempty prefix/suffix split, the explicit join/split maps are inverse, and finiteness follows by decreasing word length. The parent review checked the `Nat.card_sigma` and `Nat.card_prod` API signatures and validated `formalization.yaml` against the official v0.4 schema. These are source and metadata reviews; Lean compilation and kernel acceptance remain unperformed.
