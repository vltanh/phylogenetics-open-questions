# Certifying quintet votes for minimum quartet inconsistency

**Status: Claimed (mathematical kernel and safe domains; prior size bound credited).** Question `gramm2003-consensus.11` (Gramm, 2003, §6.7 question 3, p. 106). This is not a claim to resolve the separate MQI approximation question. The previously known polynomial low-error cleaning result already implies the linear-taxon kernel; the contribution here is the direct quintet-vote certificate and general resolution-specific pruning rule, not priority for the size bound.

For each four-set q and fifth taxon x, leave q out of its quintet and look up the unique completion of the other four resolutions. A proposed resolution a survives exactly if

    (n - 4) + [a != Q(q)] <= votes(q,a) + k.

Every feasible tree survives these domains. If n >= 2k+4 all domains must be singleton in a yes-instance. Decode, check the candidate, or return NO. Otherwise return the original instance on <= 2k+3 taxa, with optional safe domains for branching.

- [Draft paper](docs/paper.tex)
- [Source-level Lean draft](lean/QuintetKernel/Main.lean)
- [Challenge and solution](lean/palomar/QuintetKernel/)
- [Literature and repository audit](RESEARCH.md)
- [Independent executable](checks/kernel.mjs), run `node checks/check.mjs` from this directory.

Lean source was reviewed against the manuscript; compilation, kernel axiom audit and Comparator replay are not performed. The Challenge intentionally has sorries; the Solution has none. The graph-theoretic five-local compatibility theorem is an explicitly cited standard result, not formalized here. The package is a Palomar-layout draft, not a submitted or mechanically verified package. The manuscript is TeX source, not a built PDF. No empirical speed advantage over the known O(n^4) cleaning algorithm is asserted.

`cd lean && lake update && lake build` will attempt compilation with the pinned toolchain. `lake env lean scripts/Audit.lean` is the intended axiom audit.
