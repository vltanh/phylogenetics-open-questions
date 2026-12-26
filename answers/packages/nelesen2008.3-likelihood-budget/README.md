# A likelihood diagnostic for errors in order-preserving alignments

Partial answer to [nelesen2008.3](../../../questions/nelesen2008.3.json), the alignment diagnostic question in Nelesen et al. (2008), Section 4, p. 35.

The diagnostic searches valid realignments of the same raw sequences. It returns the worst likelihood ratio and a witnessing alignment for a given homology-error budget. For JC69 a further calculation bounds the maximum ratio after the rival re-fits every branch. The example certifies the unique profiled likelihood topology through five lost pairs and constructs a tie after six. Predicting accuracy from observed sequence data also requires calibrated homology coverage.

- [TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Quartet diagnostic](diagnostic/radius.py) and [example input](diagnostic/example.json)
- [Exact checker](checks/verify.py)
- [Draft Lean](lean/LikelihoodBudget/Main.lean) and [standalone Palomar source](submission.zip), with [SHA-256](submission.zip.sha256)

From this directory, run

    python3 diagnostic/radius.py diagnostic/example.json --profile-depth 7
    python3 checks/verify.py

The JSON rows are ordered a, b, c, d. The integers 0, 1 and 2 specify the splits ab|cd, ac|bd and ad|bc. Copy probabilities are ordered by pendant edges a through d and then the middle edge. Optional fields set the rival copy probabilities, the maximum number of spurious pairs, and trusted column-and-cut anchors by their zero-based indices. The profiled interval compares every rival fit to the supplied feasible target fit. The command also returns the fixed-model witness and a concrete lower-bound witness and branch vector for the profiled interval.

The seven unfinished Lean targets cover pair charges, exact budget optimization, the likelihood envelope and the quartet thresholds and witnesses. The proof of calibration and the box convergence argument appear in the manuscript. Lean and Comparator execution were deferred. The toolchain and dependency revisions are pinned.

Serita Nelesen, Kevin Liu, D. Zhao, C. Randal Linder and Tandy Warnow raised the question. The-Anh Vu-Le directed the research. OpenAI Codex developed the diagnostic, proofs, checks and Lean draft.
