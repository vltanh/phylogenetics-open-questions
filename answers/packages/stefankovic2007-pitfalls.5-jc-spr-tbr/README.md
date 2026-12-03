# The five-taxon Jukes–Cantor likelihood barrier persists under TBR

For the equal same-topology mixture in Figure 6, the posterior mixing time is exponential in the number of independent sites for sufficiently small fixed positive \(x\) under SPR or TBR proposals. The proof applies to any chain stationary for the posterior whose single-step topology changes are at most one TBR. It includes topology-marginal chains and joint chains on topologies and branch parameters. The prior is fixed and gives positive mass to interior parameter patches.

The exact constrained likelihood expansion over all 15 binary topologies gives fourth-order coefficients above 3724 for the two peaks with cherries 12,34 and 14,23. Every competing coefficient is below 3606. The peaks share no split and no quartet after deleting one leaf, so their posterior fibers cannot communicate without leaving the two peaks. An empirical likelihood gap gives an exponentially small competing posterior mass relative to each peak.

## Source and prior work

- The source asks about SPR and TBR after the Figure 6 NNI example, on pp. 118–119. Figure 1 calls the two peak topologies \(S_1,S_3\). [Štefankovič and Vigoda, 2007](https://doi.org/10.1080/10635150701245388)
- The detailed proof, Section 9, proves the NNI lower bound in Lemma 31 and Theorem 32. Remark 33, p. 187, states the global two-peak comparison and identifies the five omitted constrained calculations. The new checker includes those five and also reproduces both original exact peak coefficients. [Detailed journal proof](https://www.cs.rochester.edu/~stefanko/Publications-new/J12.pdf)
- The stationary first-exit step uses the argument of Mossel and Vigoda, Lemma 22, pp. 2232–2233. Their two-component construction has distinct generating topologies. The same-topology mixture here uses different population likelihood calculations. [Mossel and Vigoda](https://doi.org/10.1214/105051600000000538)
- Exact-ID and semantic searches in the repository and open and closed PRs found no earlier package for this question. The related same-mixture tempering PR uses only the NNI-neighbor inequalities. The homogeneous-data SPR upper bound concerns single-tree generating laws with short edges. [PR #832](https://github.com/vltanh/phylogenetics-open-questions/pull/832) · [Štefankovič and Vigoda, Theorem 1](https://doi.org/10.1137/100790550)

## Files and checks

- [Draft paper in TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Exact checker](checks/verify.py) reconstructs the star drift and Gram matrices with rational arithmetic, tests the constrained quadratic optima for all 15 topologies, and compares both deletion-quartet lists. Run with `python3 checks/verify.py`.
- [Lean definitions](lean/JcSprTbr/Defs.lean) and [eight draft statements](lean/JcSprTbr/Main.lean) for the mixture expansion, constrained scores, population gap, topology obstruction, empirical score bounds and finite posterior escape. The paper derives the high-probability posterior bound and covers joint continuous parameter chains. All eight proof bodies remain unfinished.
- [Standalone Palomar archive](submission/palomar-submission.tar.gz) and [SHA-256 checksum](submission/SHA256SUMS). The archive pins Lean v4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Lean elaboration, kernel verification and Comparator are deferred.

Daniel Štefankovič and Eric Vigoda posed the question and gave the original example and NNI analysis. The-Anh Vu-Le directed the investigation. OpenAI Codex computed the constrained coefficients and prepared the TBR proof, draft and checks.
