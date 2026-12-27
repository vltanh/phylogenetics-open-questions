# Score-equivalent scoring systems can reverse or erase UPS rankings

Partial result for [tran2017.2](../../../questions/tran2017.2.json).

## Main result

Adding `c` per consumed residue to an additive Needleman–Wunsch scoring system adds `2c` to each substitution and `c` to each indel. This preserves **every pairwise and weighted sum-of-pairs ranking** on fixed inputs.

For `AAA` versus `AAA`, candidate A aligns `AAA-` with `-AAA`. Candidate B aligns `AAA--` with `A--AA`. The UPS rankings reverse even with positive full optima and conventional score signs.

| Scores | Match | Mismatch | Gap | Full optimum | UPS(A) | UPS(B) |
|---|---:|---:|---:|---:|---:|---:|
| Shift −9/20 | 1/10 | −19/10 | −29/20 | 3/10 | 0 | 1/5 |
| Shift +9/20 | 19/10 | −1/10 | −11/20 | 57/10 | 9/19 | 37/95 |

A beats B by 3 in the ordinary additive score under every shift. Replicate each row at least once, in any common ordering. Let `M` count mixed pairs and `P` count all unordered pairs. The UPS differences A minus B are `−M/(5P)` and `8M/(95P)` in the displayed systems. The additive advantage is `3M`. Summing the projected deficits instead gives `−6M`, so minimizing the deficit always favors A.

## Projected partition deficit

The objective deletes double gaps in each pair projection, then sums the full optimum minus each reoptimized partition sum. The deficit is invariant under residue shifts and double-gap padding. Zero deficit characterizes optimality for every pairwise alignment if and only if each substitution scores at least as well as splitting it into two indels. Under this condition the ordinary score regret `R` and projected length `L` give `R ≤ PD ≤ L·R`.

A common shift can make UPS vanish for every alignment of a finite family of input pairs with positive residue counts. When the full optimum is nonpositive, no numerator is positive and the quotient is skipped.

## Scope and verification

The [source convention](SOURCE_NOTES.md) erases padding before each optimization in Algorithm 7. The [paper](docs/paper.pdf) and [Lean correspondence](CLAIM_MAP.md) cover the additive model. The effect on biological accuracy remains open.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run the exact examples, finite tests and [local checks](VERIFICATION.md) from this directory.

```sh
python checks/reference.py
python checks/verify.py
python checks/package_audit.py
python checks/make_submission.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/UPSGauge/comparator.json
```
