# Independent pair memory in ghost-transparent affine alignment

**Question:** `macse.1` (Ranwez et al., 2011). **Status:** partial theoretical progress in an explicitly defined model. The complete coding-sequence FS+ question remains open here.

## Result

If a pair projection skips any column containing a ghost, pairwise gap histories can become independent. For pair-specific directional opening increments `aL[e], aR[e]`, the exact number of continuation-memory classes is

`R = product_e (1 + [aL[e] > 0] + [aR[e] > 0])`.

The proof constructs a column that writes any one pair's state without changing any other pair, then distinguishes different canonical states by one-column suffix probes. With positive openings on every pair this gives `3^(n(n−1)/2)` states. Without ghosts the reachable states are exactly comparisons of last-residue timestamps: the established ordered-partition shapes. The new characterization identifies how the chosen ghost rule destroys that coherence, including all zero-opening degeneracies.

An exact profile-merging recurrence and reference implementation retain only the cross-profile canonical states. The implementation preserves the input annotations and returns an optimal literal interleaving under the stated model. It is not a nucleotide tokenizer or a MACSE replacement.

## Scope

The original MACSE paper motivates ghost codons but does not specify this erase-if-either-is-ghost rule as its complete multiple-codon semantics. No equivalence to all Hein or MACSE FS+ events is claimed. The state lower bound concerns unrestricted continuation scoring; it is not a running-time lower bound or a claim about reachability at one fixed profile-prefix cell. Ordinary shape methods and finite-state dynamic programming are credited to prior work.

## Files

- `docs/paper.tex`, `docs/paper.pdf`: five-page draft and full proofs.
- `lean/GhostMemory/`: explicit model, full draft proofs, ordinary-shape boundary and exact merge recurrence.
- `lean/palomar/GhostMemory/`: independent Challenge, full-source Solution replay, comparator configuration and v0.4 formalization metadata.
- `checks/ghost_merge.py`: exact merger; `checks/verify.py`: independent projected-score, reachability, quotient and brute-force merge checks.
- `SOURCE_NOTES.md`, `CHECKPOINT.md`, `THEOREM_MAP.md`, `REVIEW.md`, `VERIFICATION.md`: provenance, remaining gap, formal map and review record.
- `SUBMISSION.md`, `submission.zip`, `submission.sha256`, `manifest.json`: reproducible handoff.

## Reproduce

```bash
python checks/verify.py
python checks/ghost_merge.py checks/example.json
python lean/scripts/sync_submission.py --check
python checks/static_audit.py
python checks/package.py --check
```

The exact checks pass 2,324 profile instances against 23,436 enumerated interleavings, 20,440 projection histories, 2,283 private-program cases, and 1,728 zero-opening quotient assignments. They supplement the unrestricted proofs.

**Lean was not compiled.** The source is internally reviewed, with no proof holes in the library or Solution and deliberate holes only in the Challenge. Kernel validation, executed axiom inspection, Comparator, NanoDa, external Palomar submission, and human peer review are pending. The draft is AI-authored under the user's direction. No source-author endorsement or exhaustive novelty certification is claimed.
