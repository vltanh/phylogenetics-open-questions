# A sharp cap interval for binary NCM likelihood on binary trees

**Question:** `fischer2010.2`, Fischer and Thatte (2010): can bounded binary-state no-common-mechanism likelihood and parsimony disagree for caps arbitrarily close to `1/2`?

**Result for every binary topology and every alignment:** for

\[
1-1/\sqrt2\le u\le1/2,
\qquad \max P(S\mid T)=2^{-N}u^{\ell_T(S)}.
\]

This gives exactly the same weak order and optimizer sets for likelihood and parsimony, including ties. The theorem is uniform in taxa and sites, bounds the full continuous parameter box, and constructs attaining parameters. The companion `fischer2010.1-binary-bounded-ncm-conflict` supplies strict conflicts below this threshold.

**Scope:** topology is binary as well as the state space. The original question permits multifurcations; that remaining extension is recorded explicitly. Do not describe the present binary theorem as a formal settlement for arbitrary-degree trees.

**Verification status.** The pinned Lean build and declaration axiom audit passed. Comparator replay verified all 13 targets in Lean and Nanoda using exported environments from the shared dependency cache. The standalone Challenge has 13 intentional placeholders. The manuscript and PDF record the initial source audit.

## Contents

- `docs/paper.tex` and `docs/paper.pdf`: full draft paper and statement-to-Lean map.
- `lean/BinaryPhase/`: actual tree, Markov and parsimony definitions; regional inequalities; inductive probability bound; constructive attainment; alignment and optimizer theorems.
- `lean/palomar/BinaryPhase/`: independent Challenge, matching Solution, comparator policy and v0.4 metadata.
- `checks/verify.py` and `checks/results.json`: independent exact-rational checks.
- `SUBMISSION.md`: package contents and verification.

Run the source and diagnostic checks without compiling Lean:

```bash
python3 checks/verify.py
python3 lean/scripts/check_package.py
python3 lean/scripts/sync_challenge_defs.py --check
```

The finite checks cover 43,152 corner messages, 816 exact site maxima and 500 larger interior-parameter/witness cases. They supplement the uniform proof draft; they do not replace kernel verification.

The paper's six numbered results and the threshold arithmetic are represented by exact Challenge/Solution targets. Classical equivalence at `u=1/2` and the original open question are attributed to their sources; a bounded literature search is not a certified novelty claim.
