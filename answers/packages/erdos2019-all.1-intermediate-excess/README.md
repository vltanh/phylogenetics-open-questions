# The intermediate-excess leaf-reconstruction question (2019)

**Question:** `erdos2019-all.1`  
**Mathematical status:** **Claimed**, explicitly **dependent on PR #466**.  
**Formal status:** all three Lean Solution targets passed the pinned build and standard axiom audit.

The 2019 paper asked whether unrooted phylogenetic networks are always leaf-reconstructible in the range

\[
3 < |E|-|V| < 2^{r-1}(r-1)-2r
\]

for r labelled leaves. [PR #466](https://github.com/vltanh/phylogenetics-open-questions/pull/466) establishes a **claimed** family of nonreconstructible simple binary networks of exact excess `4r-10`, for every `r>=4`. The new arithmetic proof shows

\[
3 < 4r-10 < 2^{r-1}(r-1)-2r\qquad(r\ge4).
\]

The construction from #466 therefore gives a negative answer to the original intermediate-interval question for every `r>=4`. The 2019 paper posed the linear-excess and intermediate-interval questions separately.

The [two-page paper](docs/paper.pdf) contains the exact mathematical theorem and proof, plus dependency/novelty audit. [Lean proof](lean/IntermediateExcess/Main.lean) imports and uses the actual `LinearCFI.every_leaf_count` theorem from PR #466 and certifies the strict inequalities for all `r>=4`.

## Package

- `docs/paper.tex`, `docs/paper.pdf`: manuscript and PDF.
- `docs/RESEARCH.md`: repository and 2019/2026 literature audit.
- `lean/IntermediateExcess/Basic.lean`, `Main.lean`: arithmetic + graph-theorem corollary.
- `lean/palomar/IntermediateExcess/Challenge.lean`, `Solution.lean`: exactly three synchronized theorem targets; deliberate `sorry` only in Challenge.
- `lean/palomar/IntermediateExcess/formalization.yaml` and `comparator.json`: v0.4 Palomar metadata.
- `checks/verify.py`, `checks/verification-results.json`: exact finite diagnostic and source synchronization.
- `submission.zip`, `SHA256SUMS`, `submission.zip.sha256`: deterministic archive and checksums.

The Lean project uses the sibling `LinearCFI` package from merged PR #466. The archive contains this question directory. See [SUBMISSION.md](SUBMISSION.md) for the directory layout needed to rebuild it.

The pinned Lean build and axiom audit passed. Comparator, NanoDa, human peer review, and external Palomar submission remain pending.
