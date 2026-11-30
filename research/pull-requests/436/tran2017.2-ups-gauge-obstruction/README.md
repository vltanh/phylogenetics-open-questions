# Partial: score-equivalent alignment problems can reverse or erase UPS rankings

**Question:** `tran2017.2`, Tran–Wallinga (2017), better optimization objectives for UPS alignment.

**Status: Partial; source-reviewed Lean draft, uncompiled.** The biological objective-design question remains open. The draft supplies an exact defect characterization and a mathematically invariant replacement, without claiming better biological accuracy.

## Main result

Adding `c` per consumed residue to an additive Needleman–Wunsch scoring system adds `2c` to each substitution and `c` to each indel. This preserves **every pairwise and weighted sum-of-pairs ranking** on fixed inputs.

Nevertheless, for `AAA` versus `AAA`, the two candidates

- A: `AAA-` / `-AAA`
- B: `AAA--` / `A--AA`

have reversed UPS rankings under two score-equivalent conventional systems:

| Scores | Match | Mismatch | Gap | Full optimum | UPS(A) | UPS(B) |
|---|---:|---:|---:|---:|---:|---:|
| Shift −9/20 | 1/10 | −19/10 | −29/20 | 3/10 | 0 | 1/5 |
| Shift +9/20 | 19/10 | −1/10 | −11/20 | 57/10 | 9/19 | 37/95 |

A's true pairwise score always exceeds B's by exactly 3. Both full optima are positive, match scores are positive, and mismatch/gap scores are negative.

Duplicating the second row gives legal three-row MSAs with no all-gap columns. Their full UPS means reverse from `1/3 < 7/15` to `37/57 > 169/285`, while their true SP-score difference stays exactly 6. These actual MSA claims are separate Lean targets.

The draft also proves a common score-equivalent shift can flatten UPS on **every alignment of an arbitrary finite input family**. When the full optimum is nonpositive, all positive-numerator guards are false; no division is evaluated, including at zero optimum.

A projected partition-deficit replacement preserves score-coordinate equivalence and ignores pairwise double-gap padding. It gives A deficit 12 and B deficit 18 for every shift. Ordinary score regret is also discussed, explicitly credited as standard weighted SP up to an additive constant.

The repair also has an exact certification boundary: zero deficit characterizes pairwise optimality for **every** alignment if and only if every substitution scores at least its two split indels. In that class, ordinary score regret `R` and projected length `L` bound the deficit as `R ≤ PD ≤ L·R`. Outside the class, a single residue-pair column already supplies a false zero certificate.

## Source fidelity

The model implements Algorithm 7 of the source with an explicit convention: existing padding gaps are erased before each NW call. The source does not specify this behavior. Each singleton is reoptimized, as required by the published pseudocode. The source's Algorithm 13 uses minimum initialization but maximum updates; we analyze the numerical objective with larger values preferred, not a claimed executable behavior.

Appending a double-gap column changes UPS(A) from 9/19 to 11/19 in the positive-shift system. Such a column is redundant for two rows but can occur in a valid pair projection of an MSA. The manuscript does not claim this alone reverses the full three-row objective.

## Files and reproduction

- `docs/paper.tex`, `docs/paper.pdf`: draft and theorem correspondence.
- `lean/UPSGauge/Main.lean`: concrete NW recursion, upper bound, attainment, gauge and UPS proofs.
- `lean/palomar/UPSGauge/`: independent Challenge, complete Solution replay, Comparator and v0.4 metadata.
- `checks/reference.py`: exact rational reference evaluator.
- `checks/verify.py`: independent enumerative NW checks, direct/table partition checks, gauge/padding/witness checks.
- `SOURCE_NOTES.md`, `CLAIM_MAP.md`, `VERIFICATION.md`, `PALOMAR.md`: audit and handoff records.
- `submission.zip`: reproducible submission package.

```sh
python checks/verify.py
python lean/scripts/sync_interfaces.py
python checks/package_audit.py
python checks/make_submission.py
```

No Lean kernel check, runtime axiom inspection, Comparator/NanoDa acceptance, external Palomar submission, human peer review, or exhaustive novelty certification is claimed. Intentional proof holes occur only in the Challenge.
