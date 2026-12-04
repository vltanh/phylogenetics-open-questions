# What quartet rankings retain about neighbor joining

Two five-taxon alignments have identical strict rankings of local JC69 four-point scores yet yield different global neighbor-joining trees. For a specified pair of positive-length JC69 models, keeping only those rankings also raises the optimal Bayes error. A different local summary of $n(n-3)/2$ numerical contrasts recovers the entire merge sequence and attains the smallest possible rank of a linear summary of the topology.

The [paper](docs/paper.pdf) includes the explicit witness and scope of the statistical comparison. The [TeX source](docs/paper.tex) credits the published shifting lemma, the relationship between NJ and quartet weights, and the earlier eight-taxon hard-quartet counterexample.

Run the exact finite checks with Python 3.11 or later.

    python checks/verify.py

The standalone Palomar package is available as submission.zip. The Lean sources are under lean/ in the repository and at the archive root in the standalone package. They pin the toolchain and dependency revisions. Six proof obligations remain in QuartetInfo/Main.lean, with corresponding Challenge declarations. Lean and Comparator execution were deferred.

Katherine St. John, Tandy Warnow, Bernard M. E. Moret and Lisa Vawter posed the question. The-Anh Vu-Le directed the work. OpenAI Codex developed the draft proofs, checks and formalization.
