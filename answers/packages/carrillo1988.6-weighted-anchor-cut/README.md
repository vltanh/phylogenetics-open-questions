# A graph-cut threshold for weighted multiple alignment with one anchor string

**carrillo1988.6 · Literature and Claimed.** Carrillo and Lipman asked about weighting individual pairs and using different distance measures for different pairs. Published work includes tree-based weights and Manthey's hardness results for unrestricted weighted alignment. The new results settle the complexity threshold for a single anchor of arbitrary length with a singleton in every other row. [Original question](https://doi.org/10.1137/0148063) · [Early weighting methods](https://doi.org/10.1016/0022-2836(89)90234-9) · [Prior weighted hardness](https://doi.org/10.1016/j.ipl.2005.04.010).

For pair-specific metrics, any alignment can be normalized to use one anchor position per distinct anchor symbol. This gives a uniform metric labeling problem, one exact minimum cut for up to two anchor symbols, and a factor-two approximation for any number. Singleton symbols may be absent from the anchor. When the anchor is the fixed word `012`, binary pair weights already give MAX SNP-hardness and NP-complete decision under the common unit metric, using only the same three letters. The L-reduction has constants 14 and 1/2. It addresses a restricted weighted problem. [Paper](docs/paper.pdf) · [TeX](docs/paper.tex).

## Computation

Run `python -B checks/verify.py` with the Python standard library. The exact minimum-cut solver in `checks/anchor.py` accepts an anchor, singleton rows and a dictionary mapping supported row pairs to their weighted metrics. It returns a minimum score and the actual alignment columns for anchors with up to two distinct symbols.

The checks compare 160 small raw alignment grids, 130 minimum-cut solutions, 100 isolating-contraction instances, 11,556 vertex labelings in the hardness reduction and a complete uncontracted alignment grid for one gadget. Integer arithmetic and a fixed seed make the checks reproducible.

## Formalization

All 16 original targets compile on the original Lean 4.36.0 and Mathlib pins. All six implementation admissions are completed, and the enforcing whole-library audit checks 214 declarations, including private and generated helpers, with only standard axioms. The actual configured NanoDa and Lean default kernels accepted all 16 targets. [Verification](checks/kernel-verification.json) · [Original statement and model fidelity](checks/target-fidelity.json)

The proofs cover the actual raw column scores, normalization, canonical labeling energy, binary cut identity, isolating-set inequality, gadget auxiliary optimum, terminal repairs and decoding, and exact optimum identity. The original `two_approximation` target transfers an assumed rounding bound through a nonnegative additive base. Published max-flow and Kleinberg–Tardos algorithms, repeated contraction implementation, running-time bounds and NP/MAX SNP language encodings remain manuscript-level arguments. [Source/model report](docs/REPORT.md) · [Definitions](lean/AnchorCut/Defs.lean) · [Proofs](lean/AnchorCut/Results.lean) · [Challenge](lean/palomar/AnchorCut/Challenge.lean) · [Metadata](lean/palomar/AnchorCut/formalization.yaml)

The historical weighted-variant direction has verified literature answers. Our specified single-anchor complexity threshold remains **Claimed**, with a **Verified** formal artifact. It does not classify unrestricted weighted metric alignment or settle the unweighted metric PTAS question.

From `lean`, reproduce the checks with:

```sh
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/AnchorCut/comparator.json
```

[Current standalone archive](carrillo1988.6-weighted-anchor-cut.zip).
