## Claimed: universal two-approximation and cubic kernel for MPPH

Question: **vaniersel2008.7**, theoretical, Perfect phylogeny and character compatibility, 2008.

The original paper asks for better MPPH approximation algorithms and whether the `2^(k−1)` PH(k,*) guarantee can be attained or improved. This package gives a universal factor-two algorithm in the original unrooted four-gamete model.

Delete homogeneous binary genotype columns and identify columns equal up to complementation. If `d` columns remain, every compatible resolving output has at most `d+1` haplotypes, while every optimum `h≥2` has `d≤2h−3`. Thus any PPH feasibility solver on the compressed matrix gives at most **2 OPT−2** haplotypes after expansion. The optimum-one case is exact. The same reduction yields a decision kernel with at most **h²(2h−3)** ternary entries.

The theoretical wrapper runs in **O(nm)** with the published linear-time PPH solver. The included self-contained GF(2) backend is polynomial, with an explicit correctness argument and exact checks; it is not claimed to be that linear-time implementation. A tight family shows the generic any-feasible-output ratio can approach two, without claiming approximation hardness below two.

### Previous work and literature status

The audit covered main, branches, local prior work, and **362 open/closed PRs with descriptions**. A final refresh of the latest 100 PRs (numbers 348–448) and all-author exact-ID/MPPH searches found no overlap. No previous attempt on this question was found. Adjacent questions `.2` and `.10` in PR #12 were excluded.

Primary-source/later-literature searches found no direct earlier universal two-approximation or polynomial MPPH kernel. This negative finding is bounded by the documented search. The original paper already proves APX-hardness; linear-time PPH feasibility, the phase-equation viewpoint, and the classical row/split/laminar counts are existing results, explicitly credited. This submission claims their approximation and kernel consequence, not those background results.

### Contents and verification

One question directory contains the draft paper/PDF, full source-reviewed Lean scripts, independent Palomar challenge and solution for ten targets, official-schema metadata, executable approximation/kernel, exact verifier, prior-work audit, and deterministic archive with hashes.

Checks passed on 3,440 matrices, 20,640 kernel budget decisions, 2,086 nonempty compatible row families, 906 laminar families, 100 seeded expansion cases, and sharpness parameters through 50. Independent agents reviewed the actual matrix model, proofs and backend.

**Status: Claimed.** Lean compilation, comparator execution and Nanoda were not run, as requested. All numbered finite paper statements have matching targets; the code/runtime, external feasibility/hardness results, elementary `k≤1` observation and parameterized sharpness example are explicitly outside the Lean target list. No proof holes occur in the solution or proof modules. Please apply the `Claimed` label if available.
