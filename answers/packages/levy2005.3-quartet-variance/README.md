# Quartet-variance reduction for neighbor joining with subtree weights

**Question** `levy2005.3`

This draft chooses the weight of a common-weight neighbor-joining reduction by minimizing the total variance of the resulting quartet contrasts. The resulting loss is invariant under pendant shifts. Independent raw subtree errors still yield correlated pair estimates. The draft gives an explicit first-step weight in terms of only two variance totals, and a membership-based update that preserves the covariance across successive fixed reductions.

The rule strictly improves the chance of the correct final split in a five-taxon Gaussian model when the first cherry is fixed and correct, the other three taxa are exchangeable under the noise law, and the two exclusive variance totals differ. For more taxa the theorem concerns reduced quartet variance. It leaves adaptive selection risk and empirical error estimation open.

- [Draft paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Primary source and repository review](docs/SOURCES.md)
- [Python reconstruction and covariance update](checks/reduction.py) and [exact synthetic checks](checks/verify.py)
- [Lean statement correspondence](docs/FORMALIZATION.md)
- [Standalone Palomar source](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256)

Run `python -B checks/verify.py`. It checks 320 projection identities, 108 first weights, 2,885 updated covariances, two exact Gaussian contrast covariances, and 70 clean-tree and shared-edge examples. Run `python checks/package.py` to verify the archive.

Dan Levy, Ruriko Yoshida and Lior Pachter posed the question, and Olivier Gascuel supplied the common-weight reduction precedent. The-Anh Vu-Le directed the work. OpenAI Codex developed the proof, source comparison, checks and draft Lean statements. Lean compilation and Comparator were deferred.
