# Correlated ambiguity can reverse quartet rank scores

**Verification update (2026-12-01): Partial scope preserved.** The pinned build and all 17 original targets pass. Con-ron, NanoDa and Lean accept the solution; the enforcing whole-library audit checks 195 public/private declarations using only the standard three axioms. See [the current audit](docs/AUDIT.md). The original manuscript/PDF are retained unchanged; their source-creation verification wording is historical.


**Question:** `chifman2015.2` (Chifman and Kubatko, 2015), the proposed extension of SVDQuartets to ambiguous observations. **Status: Partial research advance; pinned Lean build and kernel verification passed.**

The draft gives an explicit failure mechanism for uniform distribution of ambiguity codes. Every reported code contains its true state. Every conditional leaf channel is invertible. Nevertheless, site-specific seeds shared by taxa 1 and 3, and separately by taxa 2 and 4, force the pooled rank score to favor `13|24` when the true species-tree split is `12|34` and pendant substitution segments are sufficiently long.

For every alphabet size `k ≥ 2`, every rank threshold `1 ≤ r < k²`, and **every latent law** above the four pendant segments, a sufficient retention bound is

```
0 < eta < 1 / (16 k² (16k - 15)).
```

For DNA this is `eta < 1/12544`, with the usual rank threshold 10. The proof concerns actual Frobenius distance to rank-at-most-`r` matrices; no assumed score gap or numerical singular-value computation supplies the conclusion. All ordinary MSC parameters can remain positive and finite by adding a common finite JC pendant length.

Recorded observation designs allow correction before pooling. The package proves a finite-design inversion identity and an explicit deterministic error bound. For the constructed ambiguity mechanism, the seed and reported code recover the original character exactly, so correction returns the original finite alignment frequencies without error amplification.

## Deliverables

- `docs/paper.tex` and `docs/paper.pdf`: self-contained manuscript, with numbered results mapped to Lean declarations.
- `lean/Ambiguity/{Defs,Channels,Gap,Main}.lean`: complete proof-script drafts, with no admitted library proofs or new axioms.
- `lean/palomar/Ambiguity/`: independent Challenge, Solution, Comparator policy, and v0.4 metadata; **17 targets**.
- `checks/correct_designs.py`: exact rational reference decoder for calibrated, recorded, finite observation designs.
- `checks/verify.py`, `checks/results.json`: independent exact computations and separately identified numerical SVD checks.
- `VERIFICATION.md`, `SOURCES.md`, `SUBMISSION.json`: scope, review record, literature boundary, and submission instructions.
- `submission.zip`, checksum, and manifest: reproducible source package.

## Reproduce

```sh
python checks/verify.py > checks/results.json
python checks/correct_designs.py checks/example.json
python lean/scripts/sync.py --check
python checks/static.py --schema /path/to/formalization.schema.json
python checks/package.py
```

The decoder accepts JSON with a finite alphabet, four column-stochastic square matrices per recorded design, and normalized stratum frequencies. `checks/example.json` is a complete two-state example. It checks matrix dimensions and invertibility and returns exact rational corrected frequencies. The input `l1_error_bound` values are supplied certificates; the program does not estimate them from sample sizes. Corrected empirical frequencies may be signed.

Reproduce the executed pinned Lean checks:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/Ambiguity/comparator.json
```

The full build, all original targets, whole-library audit and both independent kernels passed. Use `lake env lake comparator --config=../checks/integration-evidence/comparator-both.json` to reproduce both independent kernels. See `docs/AUDIT.md` and the portable evidence.

## Scope and attribution

The original paper already proves its rank theorem for general finite alphabets. PAUP* already supports ambiguity handling and multiple individuals. Fixed, independently applied, nonsingular observation channels are also compatible with established model extensions. Those are not claimed as new results.

The proposed contribution is the explicit **correlated, support-compatible ambiguity** counterexample, its uniform finite-terminal score certificate, and its connection to recorded-design correction. Matrix inversion, stochastic contraction, and Neumann-series bounds are standard ingredients. A targeted source search found no identical construction; exhaustive novelty verification and independent human review remain outstanding.

This is not a counterexample to SVDQuartets under its correctly observed MSC assumptions. It does not establish the frequency of the constructed observation mechanism in actual sequencing data. Unknown observation mechanisms, missing design labels, general genotyping/ascertainment models, and the remaining multiple-individual and non-DNA applications are open here. A genotype reporting two genuine alleles is distinct from the uncertainty-set mechanism in this paper.

The directory follows `fischer2025-perfect.3-fixing-taxon-extremum`. The-Anh Vu-Le directed the research; OpenAI Codex developed and wrote this draft. The original authors were not contacted. Apache-2.0, as in the repository.
