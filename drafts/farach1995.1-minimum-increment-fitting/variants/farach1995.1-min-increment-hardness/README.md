# Minimum increment to an additive tree under L∞

**Question:** farach1995.1 — Farach, Kannan and Warnow (1995), DOI 10.1007/BF01188585.

**Status: Claimed.** The decision problem is NP-complete even with bound 4 and matrix entries in {0,2,6,7,9,10,18,20}. The robust one-sided gadget gives gap 4 versus 17/4, excluding approximation factors strictly below 17/16 unless P=NP. The input is a nonnegative dissimilarity, not necessarily a metric. The proof adapts Agarwala et al.'s symmetric reduction (1999); Ma et al. (1999) also report hardness and a three-approximation for the increment objective. Their attribution to Wu et al. comes from Section 3 of their paper. The midpoint proof improves the gap for the witness matrix in #500. The main package records the published resolution and gives separate centering results. [Main package](../../README.md), [earlier threshold-four reduction](../farach1995.1-one-sided-hardness-pr-500/README.md).

- `docs/paper.tex`: complete mathematical proof, input table, all-pair completeness, quantitative soundness, NP membership, literature audit.
- `lean/IncrementHardness/Defs.lean`: explicit tree geometry interface and constraint definitions.
- `lean/IncrementHardness/Main.lean`: proofs of clipping and the full geometric soundness gap. Tree path identities are explicit hypotheses, justified in the paper.
- `lean/palomar/IncrementHardness/{Challenge,Solution}.lean`: matching statement and solution files for review.
- `checks/completeness.py`: finite local case audit of the satisfying-assignment witness.

The pinned Lean build and local axiom audits passed for both Challenge/Solution targets and the supporting geometry proofs. The manuscript proves the star witness, complexity transfer and NP membership. The default Lean kernel accepted both targets in Comparator. NanoDa replay is pending. [Verification details](checks/AUDIT.md).

## Reproduction

```sh
python3 checks/completeness.py
cd lean
lake exe cache get
lake build
```
