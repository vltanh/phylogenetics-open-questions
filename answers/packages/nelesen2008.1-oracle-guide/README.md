# An affine guide-tree objective can transmit the guide split to likelihood inference

Partial answer to [nelesen2008.1](../../../questions/nelesen2008.1.json), the FTA result observed by Nelesen et al. (2008), Section 3.2, p. 34, Figure 4.

On the same four raw sequences, changing the guide moves one gap and replaces the only fully observed split-informative column with a column for the other guide. The alignments uniquely optimize the reported affine objective. Each is also reached by a single accepted neighbor-consensus update from a common initialization when the triple alignment is exactly optimized. Exact profiled JC69 likelihood chooses the supplied guide. On a positive-probability realization from one of those trees the true homology alignment gives the wrong tree, while the oracle guide's alignment loses 30% of true residue pairs and recovers the generating tree.

- [Manuscript source](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Exact finite checker](checks/verify.py), run with python3 checks/verify.py
- [Draft Lean definitions](lean/OracleGuide/Defs.lean) and [statements](lean/OracleGuide/Main.lean)
- [Standalone Palomar source](submission.zip), with [SHA-256](submission.zip.sha256)

The four draft obligations cover the affine optimum, strict profiled likelihood comparison, positive probability of the observed true alignment and loss of true pairs. The one-update observation and the details of the finite rational certificate appear in the manuscript and checker. Lean and Comparator execution were deferred. The toolchain and dependency revisions are pinned.

The historical DCA and RAxML runs and the contribution of this mechanism to the reported 25- and 100-taxon averages remain open. Serita Nelesen, Kevin Liu, D. Zhao, C. Randal Linder and Tandy Warnow raised the original question. The-Anh Vu-Le directed this work. OpenAI Codex developed the witness, proofs, checks and Lean draft.
