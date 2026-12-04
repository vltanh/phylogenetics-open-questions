# Gene tree uncertainty in biological duplication–loss parsimony

Partial answer to [bayzid2018.4](../../../questions/bayzid2018.4.json), the reconciliation and gene tree uncertainty question in Bayzid and Warnow (2018), Conclusion, p. 11.

Marginal gene-clade splits determine expected duplication and loss counts on each species branch, the expected gene tree parsimony objective and copy-pair orthology probabilities under LCA reconciliation. Conditional clade amalgamation preserves these expectations even when it changes the distribution of total cost. The manuscript gives an exact constrained search and an unrestricted O(n·3ⁿ + M) arithmetic algorithm from M compact records.

- [TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Exact finite checker](checks/verify.py), run with python3 checks/verify.py
- [Draft Lean definitions](lean/ReconciliationUncertainty/Defs.lean) and [statements](lean/ReconciliationUncertainty/Main.lean)
- [Standalone Palomar source](submission.zip), with [SHA-256](submission.zip.sha256)

The six unfinished Lean targets cover expected cost, event localization, the constrained optimal substructure, clade marginal preservation, copy-pair orthology and the variance example. The full cost-distribution recurrence and time bound appear in the manuscript. Lean and Comparator execution were deferred. The toolchain and dependency revisions are pinned.

The distributions of candidate gene trees are supplied. Calibrating them and distinguishing technical non-detection from biological gene loss remain open. Md Shamsuzzoha Bayzid and Tandy Warnow posed the question. The-Anh Vu-Le directed this research. OpenAI Codex developed the results, checks and Lean draft.
