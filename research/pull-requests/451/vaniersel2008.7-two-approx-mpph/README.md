# Claimed: a universal two-approximation for MPPH

**Question:** `vaniersel2008.7`, Perfect phylogeny and character compatibility, theoretical, 2008.
**Status:** **Claimed**. Complete mathematical argument and source-reviewed Lean draft; no Lean compilation or kernel verification has been performed.

After deleting homogeneous binary genotype columns and identifying columns equal up to complementation, let `d` be the number of remaining columns. Any perfect-phylogeny feasibility solver on this reduced instance gives an expanded compatible resolution with

- at most `d + 1 ≤ 2 OPT − 2` distinct haplotypes when `OPT ≥ 2`;
- exactly one haplotype when `OPT = 1`.

This gives a universal factor-two approximation in the original unrooted, four-gamete model. With a published linear-time PPH feasibility oracle, the entire algorithm takes `O(nm)` time. The supplied self-contained GF(2) backend is polynomial and is **not** claimed to implement that linear-time oracle.

The same reduction gives a decision kernel with at most `h²` distinct genotype rows and `2h − 3` columns for a haplotype budget `h ≥ 2`, hence at most `h²(2h − 3)` ternary entries. A sharpness family shows that the guarantee for arbitrary feasible backend output can approach factor two; it does not establish approximation hardness below two.

## Contents

- `docs/paper.tex`, `docs/paper.pdf`: draft paper, including proofs and explicit formalization boundary.
- `lean/MPPHTwoApprox/`: actual Boolean matrices, coordinate reduction, laminar count, row and split bounds, approximation and kernel proofs.
- `lean/palomar/MPPHTwoApprox/`: independent challenge, solution, comparator and official-schema metadata for ten targets.
- `checks/algorithm.py`: executable approximation and decision kernel.
- `checks/verify.py`: independent exact finite checks.
- `SOURCES.md`, `SELECTION.md`: primary-source and prior-repository audits.
- `submission.zip`, manifest and SHA-256: deterministic Palomar package.

## Run

From this directory:

```bash
python checks/algorithm.py examples/small.json
python checks/algorithm.py examples/small.json --kernel 3
python checks/algorithm.py --sharp 5
python checks/verify.py
python checks/package.py
```

Input is a JSON list of genotype rows over `0,1,2`, or an object with a `genotypes` field. The approximation reports infeasibility or a valid resolving haplotype set and a certified column lower bound. Kernel mode reports `yes`, `no`, or `kernel`; the last status means the emitted reduced instance still needs a decision algorithm.

## Verification and scope

Exact checks passed on **3,440** matrices, with **20,640** budget decisions, **2,086** nonempty compatible binary row families through four columns, **906** laminar families on nonempty ground sets of size at most four, 100 seeded expansion cases, and sharpness parameters 2 through 50. Independent agents reviewed the original problem model, literature, mathematical proofs, Lean source and feasibility backend.

All numbered finite paper statements have matching challenge/solution targets. The canonical reduction is represented by a directly checkable coordinate certificate, whose fields are verified by the implementation. The program, runtime analysis, external feasibility/hardness results, elementary `k ≤ 1` observation, and parameterized sharpness example are explicitly outside the Lean target list. The challenge contains ten intentional problem stubs; the solution and proof modules contain no proof holes or additional axioms.

No prior attempt on this question was found in the audited repository main, branches, or 362 PRs. No direct literature antecedent for the universal guarantee or cubic MPPH kernel was located in the documented search. Classical counting facts and established PPH algorithms are credited; novelty remains subject to review.
