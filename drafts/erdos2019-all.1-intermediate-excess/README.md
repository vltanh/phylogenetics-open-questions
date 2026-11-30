# The intermediate-excess leaf-reconstruction question (2019)

**Question:** `erdos2019-all.1`  
**Mathematical status:** **Claimed**, explicitly **dependent on PR #466**.  
**Formal status:** source-reviewed, uncompiled Lean draft; no kernel verification.

The 2019 paper asked whether unrooted phylogenetic networks are always leaf-reconstructible in the range

\[
3 < |E|-|V| < 2^{r-1}(r-1)-2r
\]

for r labelled leaves. [PR #466](https://github.com/vltanh/phylogenetics-open-questions/pull/466) establishes a **claimed** family of nonreconstructible simple binary networks of exact excess `4r-10`, for every `r>=4`. The new arithmetic proof shows

\[
3 < 4r-10 < 2^{r-1}(r-1)-2r\qquad(r\ge4).
\]

Thus, **conditional on the mathematical correctness of #466**, the original intermediate-interval universal reconstructibility question is answered **No for every r>=4**. This is a consequence of the previous construction, not a new construction; the original 2019 paper posed both questions separately.

The [two-page paper](docs/paper.pdf) contains the exact mathematical theorem and proof, plus dependency/novelty audit. [Proof draft](lean/IntermediateExcess/Main.lean) imports and uses the actual `LinearCFI.every_leaf_count` theorem from PR #466 and certifies the strict inequalities for all r; it does not assume graph equivalence or reconstructibility as an axiom.

## Package

- `docs/paper.tex`, `docs/paper.pdf`: manuscript and PDF.
- `docs/RESEARCH.md`: repository and 2019/2026 literature audit.
- `lean/IntermediateExcess/Basic.lean`, `Main.lean`: arithmetic + graph-theorem corollary.
- `lean/palomar/IntermediateExcess/Challenge.lean`, `Solution.lean`: exactly three synchronized theorem targets; deliberate `sorry` only in Challenge.
- `lean/palomar/IntermediateExcess/formalization.yaml` and `comparator.json`: v0.4 Palomar metadata.
- `checks/verify.py`, `checks/verification-results.json`: exact finite diagnostic and source synchronization.
- `submission.zip`, `SHA256SUMS`, `submission.zip.sha256`: deterministic archive and checksums.

**Stacked PR:** the base is the branch `research/induced-erdos2019-2-linear-20261129` of #466, so this PR changes exactly one *new* question directory; it cannot be merged independently without upstream #466 or an equivalent independently reviewed construction. The local archive contains this new question directory; read [SUBMISSION.md](SUBMISSION.md) to reproduce its sibling upstream dependency.

There was **no Lean compilation, elaboration, executed axiom audit, Comparator or NanoDa run**, no human peer review, and no external Palomar submission or acceptance. All claimed mathematics remains subject to source and priority review.
