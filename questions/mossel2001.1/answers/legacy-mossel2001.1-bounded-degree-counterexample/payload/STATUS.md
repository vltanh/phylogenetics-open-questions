# Status: Claimed

- **Question:** `mossel2001.1`, Mossel (2001), Remark 13.
- **Claim:** Both proposed general-tree extensions of Theorems 1 and 2 fail.
  One fixed spherically symmetric tree has branching number 2, out-degrees 1 or
  16, and nonreconstruction for all finite reset channels with full-support
  stationary vector and `0 ≤ λ ≤ 3/5`.
- **Strength:** The same tree works for every finite alphabet and every allowed
  asymmetry, so allowing the thresholds to depend on the whole tree does not
  rescue either statement.
- **Mathematical status:** Complete draft argument, source-reviewed by the
  originating agent and a separate agent; independent external review pending.
- **Lean status:** Proof bodies supplied; source review only. No compilation,
  kernel axiom audit, or comparator run. No library/Solution holes or added axioms
  occur in the text. This is not a kernel-verification claim.
- **Computational checks:** Exact rational and finite-channel checks pass;
  see `checks/results.json`.
- **Formal scope:** The finite probability bridge, terminal-path theorem,
  exact level-count certificates, budget decay and stage limit are in Lean.
  The standard flow/cutset interpretation as branching number and Mossel's
  published regular-tree positive results are background applications.
- **Not claimed:** A minimum-out-degree-two counterexample; an optimal degree
  bound; the largest possible interval of eigenvalues; a topology-estimation
  sample-complexity lower bound; priority over all unpublished or unlocated work.
- **Repository change:** One self-contained question directory; no catalogue
  status edits or changes to other question directories.
- **Palomar:** Package prepared, not submitted; compilation and comparator
  remain explicit future verification gates.
