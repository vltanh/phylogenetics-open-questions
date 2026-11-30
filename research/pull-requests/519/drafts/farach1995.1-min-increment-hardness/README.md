# Minimum increment to an additive tree under L∞

**Question:** farach1995.1 — Farach, Kannan and Warnow (1995), DOI 10.1007/BF01188585.

**Status: Claimed (mathematical proof; novelty not asserted).** The decision problem is NP-complete even with bound 4 and matrix entries in {0,2,6,7,9,10,18,20}. The robust one-sided gadget gives gap 4 versus 17/4, excluding approximation factors strictly below 17/16 unless P=NP. The input is a nonnegative dissimilarity, not necessarily a metric. The proof adapts Agarwala et al.'s symmetric reduction (1999); Ma et al. (1999) also report hardness and a three-approximation for the increment objective. Their attribution to Wu et al. needs source checking, so priority is not claimed.

- `docs/paper.tex`: complete mathematical proof, input table, all-pair completeness, quantitative soundness, NP membership, literature audit.
- `lean/IncrementHardness/Defs.lean`: explicit tree geometry interface and constraint definitions.
- `lean/IncrementHardness/Main.lean`: draft proof of clipping and the full geometric soundness gap. Tree path identities are explicit hypotheses, justified in the paper.
- `lean/palomar/IncrementHardness/{Challenge,Solution}.lean`: matching statement and solution files for review.
- `checks/completeness.py`: finite local case audit of the satisfying-assignment witness.

Lean was manually drafted and reviewed but not compiled. The star table and polynomial-time reductions/LP membership are prose proofs, not fully encoded in Lean. The package has not been validated or submitted to Palomar. No PDF is built. See checks/AUDIT.md.
