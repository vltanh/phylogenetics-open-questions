# Universal five-taxon agreement

**Partial for habib2024.7.** One particular unrooted binary species-tree host first guarantees an agreeing five-taxon restriction at 11 leaves. Every binary host guarantees one at 13 leaves. There are exactly 19 minimal universal shapes under restriction, including five on 11 leaves, nine on 12 and five on 13. The result applies to arbitrarily many genes. With unequal gene leaf sets, a prespecified species tree works for every possible input precisely when each gene's restricted host contains a minimal witness. In particular 13 leaves per gene suffice without a global set of shared taxa.

All 1,132 unlabelled seventeen-leaf shapes have explicit six-leaf avoiding opponents, giving the further lower bound n(6) ≥ 18. The general threshold has a quadratic lower bound and exponential upper bound. Two targeted bounded-conflict SAT searches on possible six-agreement hosts at 20 and 22 taxa ended undecided. Neither search contributes a bound. Determining the exact sizes above k=5 and the asymptotic order remains open.

## Proof artifacts

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Finite host classification](checks/cases.json) · [DRAT receipts](checks/proof-receipts.txt)

The primary classification lists 52 candidate hosts. Every negative case includes an actual labelled opponent with no five-agreement. Every positive case has a compressed DRAT certificate. A distinct exhaustive edge-insertion algorithm, independent of the SAT encoding, examined precisely 303,749 search nodes over these cases. The finite six-leaf bound uses cherry-deletion encodings for actual opponent trees. Its check examines every six-subset.

The TeX/PDF built successfully. The shape induction, all negative certificates, the topology enumerator, 19 independent DRAT proof replays, six-leaf opponent checks, and the Palomar v0.4 schema, comparator and shared-definition checks ran. Lean compilation and kernel replay were deferred. All nine library proofs and nine challenge proofs are unfinished.

## Reproduction

Use a disk-backed working directory for the compiled enumerator and for certificate replay. The Python verifiers use the standard library. For the DRAT proofs the replay used DRAT-trim revision 2e3b2dc0ecf938addbd779d42877b6ed69d9a985. The checks were generated with Python-SAT's CaDiCaL 1.9.5 interface. Solver discovery is unnecessary for replay. [DRAT-trim source](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985)

    c++ -O3 -std=c++17 checks/avoid.cpp -o /path/to/disk/avoid
    python checks/verify.py --enumerator /path/to/disk/avoid --drat-trim /path/to/drat-trim --scratch /path/to/disk/replay
    python checks/six.py
    python lean/scripts/sync_challenge_defs.py --check

The SAT formulas use the thin saturated quartet characterization of Huber, Moulton, Semple and Wu, Theorem 1, with exactly one resolution per four labels. A negative solver result alone is insufficient for the positive cases; the checker reconstructs each formula and verifies its identity against the proof receipt.

## Source bridge and attribution

Habib, Roy, Hasan, Rahman and Bayzid introduced the selected-host question (2024, Conclusions p. 19) and proved the four-leaf threshold. The manuscript credits the prior extremal MAST, caterpillar, quartet and first-moment results. The Formal Phylogenetics catalogue supplied question discovery and a comparison with PR 349 on optimizing one specified gene-tree profile. Searches of the original papers, the repository and all-state PRs located no earlier resolution of this five-leaf host classification.

The project submitter is vltanh. OpenAI Codex performed the manuscript drafting, mathematical development, finite search, code, draft formalization and package checks with assistance from its research agents. The package records no independent human mathematical or semantic assessment. The [definitions](lean/UniversalFive/Defs.lean) specify complete saturated quartet profiles, restriction along a label embedding, and the splits of each of the 19 concrete shapes. The [draft targets](lean/UniversalFive/Results.lean) cover heredity, classification and minimality, the two thresholds, unequal taxon sets, the six-leaf lower bound, and the finite counting and caterpillar bounds. The Stirling limit and executable verification have manuscript and code proofs. [Original article](https://doi.org/10.1186/s12862-024-02309-z)
