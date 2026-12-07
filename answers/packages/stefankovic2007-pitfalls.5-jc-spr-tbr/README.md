# The five-taxon Jukes–Cantor likelihood barrier persists under TBR

For the equal same-topology mixture in Figure 6, the worst-start posterior mixing time has an exponential lower bound in the number of independent sites for sufficiently small fixed positive \(x\). The result applies to topology-marginal and joint chains stationary for the posterior whose single-step topology changes are at most one TBR, including SPR. The prior is fixed and gives positive mass to interior parameter neighborhoods.

The exact constrained likelihood expansion over all 15 binary topologies gives fourth-order coefficients above 3724 for the two peaks with cherries 12,34 and 14,23. Every competing coefficient is below 3606. The peaks share no split and no quartet after deleting one leaf, so their posterior fibers cannot communicate without leaving the two peaks. An empirical likelihood gap gives an exponentially small competing posterior mass relative to each peak.

## Source and prior work

- The source asks about SPR and TBR after the Figure 6 NNI example, on pp. 118–119. Figure 1 calls the two peak topologies \(S_1,S_3\). [Štefankovič and Vigoda, 2007](https://doi.org/10.1080/10635150701245388)
- Section 9 proves the NNI lower bound in Lemma 31 and Theorem 32. Remark 33, p. 187, states the global two-peak comparison. The coefficient checker solves the constrained quadratic fit on every competing topology. [Detailed journal proof](https://www.cs.rochester.edu/~stefanko/Publications-new/J12.pdf)
- The stationary first-exit step follows Mossel and Vigoda, Lemma 22, pp. 2232–2233. Their Theorem 7 gives a TBR lower bound for mixtures with distinct generating topologies. [Mossel and Vigoda](https://doi.org/10.1214/105051600000000538)

## Files and checks

- [Manuscript in TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Exact checker](checks/verify.py) reconstructs the star drift and Gram matrices with rational arithmetic, tests the constrained quadratic optima for all 15 topologies, and compares both deletion-quartet lists. Run with `python3 checks/verify.py`.
- [Lean proofs](lean/JcSprTbr/Main.lean) establish the quadratic certificate rule, separation of the tabulated coefficients, TBR nonadjacency, uniform empirical score bounds and finite posterior escape. The manuscript derives the optimizer expansion and high-probability posterior ratio, including joint continuous parameter chains.
- [Comparator](lean/palomar/JcSprTbr/comparator.json), [Palomar metadata](lean/palomar/JcSprTbr/formalization.yaml), [standalone source archive](submission/palomar-submission.tar.gz) and [SHA-256 checksum](submission/SHA256SUMS). From `lean/`, run `lake build` and `lake env lean scripts/Audit.lean`.

Daniel Štefankovič and Eric Vigoda posed the question and gave the original example and NNI analysis. The-Anh Vu-Le directed the investigation.
