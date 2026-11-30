# Exact taxon deletion is NP-hard

**Question:** `bordewich2016-reconstructing.3` — largest taxon subset whose exact distance sets are realized by an ultrametric tree-child network.

**Result: Claimed.** The minimum number of deleted taxa is exactly the minimum vertex-cover size on an explicit family of instances. This is a hardness answer to the original computational question. The pinned Lean build, local axiom audit, and default-kernel Comparator check passed for all 39 Solution targets.

## Result

For any simple graph `G` on `n ≥ 2` vertices, construct `2n` taxa `uᵢ,wᵢ`. Within each pair the distance is `4n`. Between groups `i < j`, every distance is `4n+j`, except that an edge `ij` lowers the `uᵢ,uⱼ` entry by one. Every input distance set is a singleton.

- All off-diagonal distances are integers in `[4n,5n]`. The aspect ratio is at most `5/4`, and all ordinary triangle inequalities on distinct taxa are strict.
- A vertex cover `C` yields an exact positive-length rooted binary ultrametric tree after deleting precisely `{uᵢ : i ∈ C}`.
- Every exact network realization after deleting `K` yields a vertex cover `{i : uᵢ ∈ K or wᵢ ∈ K}` of size at most `|K|`.
- Therefore the deletion optimum is `τ(G)` and the maximum retained size is `2n−τ(G)=n+α(G)`. Approximation factors transfer for minimizing deletions.
- Under the Unique Games Conjecture, a polynomial `(2−ε)` approximation for minimizing deletions is ruled out by the standard Vertex Cover hardness theorem, for every fixed `ε > 0`.
- The full input is unrealizable exactly when `G` has an edge, so the original question's promise of invalid full input is respected.

The lower bound uses only finite rooted nonnegative equidistant directed acyclic graphs. The upper bound uses positive rooted binary trees. The same optimum therefore holds for every intervening network class with exact up-down distance-set semantics, including the authors' tree-child model.

## Prior work and novelty boundary

**General ultrametric-outlier hardness was already answered in the literature.** Sidiropoulos–Wang (2015), Appendix B.2, and Sidiropoulos–Wang–Wang (SODA 2017), Theorem 7.2, supply the paired-point Vertex Cover framework. Their common inter-group height gives a multifurcation. The contribution here replaces that height with an ordered binary hierarchy, supplies positive-edge witnesses, and proves the exact singleton-network bridge required by the 2016 question.

Chan–Jansson–Lam–Yiu (2006) also proved largest-submatrix hardness for galled networks. Their model asks for **one matching path**, allowing other path lengths, so their theorem does not establish the exact-set result here. The paper and research audit explain both comparisons. No prior substantive repository attempt for this question was found in the audited history, branch trees, and open/closed PRs.

## Contents

- `docs/paper.tex`, `docs/paper.pdf`: mathematical draft and complete proofs.
- `lean/BinaryUltrametricDeletion/`: explicit definitions and proofs.
- `lean/palomar/BinaryUltrametricDeletion/`: independent Challenge, Solution, Comparator configuration and metadata.
- `docs/PAPER_LEAN_MAP.md`: exact mathematical/formal scope correspondence.
- `research/AUDIT.md`: source-model and repository-prior-work audit.
- `checks/verify.py`, `checks/results.json`: reproducible exact finite checks.
- `VERIFICATION.md`, `SUBMISSION.md`: verification boundary and Palomar handoff.
- `palomar-submission.zip`: complete review package with manifest and checksum.

The structure follows `fischer2025-perfect.3-fixing-taxon-extremum`. No external Palomar submission or source-author endorsement is asserted.
