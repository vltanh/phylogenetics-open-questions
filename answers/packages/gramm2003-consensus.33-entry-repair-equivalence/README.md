# Entry removal and error correction: a verified equivalence

**Question:** `gramm2003-consensus.33`, Gramm (2003), Section 10.1.2, pp. 171 and 173.

**Result:** weighted Minimum Entry Removal (MER) and Minimum Error Correction (MEC) have exactly the same feasible budgets, for arbitrary missing-data patterns, alphabets, and numbers of haplotypes. Explicit transformations convert an erasure solution into a correction of no greater cost, and a correction into an erasure of exactly the same cost. The binary diploid fragment-graph characterization and literal vertex-deletion semantics are also proved.

This package formalizes the known equivalence and fragment-graph reduction. It corrects a stale catalogue status; it does **not** claim a new FPT algorithm or a new graph reduction.

## Answer to the historical question

- **Removal count:** FPT for unweighted binary diploid matrices, including arbitrary gaps. Apply the proved equivalence to Bonizzoni et al., CPM 2015, Theorem 6(2), which proves MEC FPT in the number of corrections.
- **Internal gap length alone:** no FPT algorithm unless P = NP. Cilibrasi et al. (2007) prove MEC NP-hard for gapless fragments; the identity-on-input equivalence transfers this to MER at gap parameter zero.
- The equivalence permits arbitrary nonnegative integral cell weights and arbitrary ploidy, but the cited FPT theorem is specifically the original unweighted binary diploid result. No broader complexity conclusion is asserted.

The gapless hardness theorem is published; it is stronger evidence than the personal communication cited for it in the original 2003 thesis. Internal gap length should not be confused with total fragment length.

## Files and verified scope

- `docs/paper.tex`, `docs/paper.pdf`: matching research note. Every numbered mathematical statement is formalized. Published FPT and NP-hardness results are explicitly external.
- `lean/EntryRepair/Defs.lean`: actual `Option`-valued matrices, assembly witnesses, erasure, correction, and weighted edit cost.
- `lean/EntryRepair/Equivalence.lean`: explicit transformations and universal weighted budget equivalence.
- `lean/EntryRepair/Graph.lean`: partition characterization, known protected-anchor graph, induced-deletion identity, and budget-preserving equivalence.
- `lean/palomar/EntryRepair/`: independent challenge, solution, Comparator configuration, and formalization metadata.
- `checks/repair.py`: runnable witness transformations, graph construction, BFS assembly recovery, and exponential exact reference solver. This is independently checked Python, not extracted Lean and not the cited FPT algorithm.

## Reproduce

From this directory:

```sh
python checks/verify.py
python checks/repair.py < checks/example.json
cd lean
lake build
lake env lean scripts/Audit.lean
python scripts/sync_challenge.py --check
export PATH="$(dirname "$(elan which lean)"):${PATH}"
lake comparator --config=palomar/EntryRepair/comparator.json --json
```

Lean is pinned to `leanprover/lean4:v4.37.0-rc1`, with **no Mathlib dependency**. The strict audit passes for 77 library/Solution declarations, permitting only `propext`, `Classical.choice`, and `Quot.sound`. All five challenge targets are exact library statements, with definitions synchronized by script. The only `sorry` occurrences are the five intentional statement-only Challenge placeholders.

Independent checks pass on 1,567 binary matrices, 32,001 induced graphs, 61,602 witness transformations, and 256 ternary triploid matrices; three malformed inputs are rejected. [CI run 46281454176, entry-repair job](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46281454176/job/141404443397) verifies source commit [7939169](https://github.com/vltanh/phylogenetics-open-questions/commit/7939169b9e22825904d0484f037cbe88f5e157f7): the clean sandboxed Comparator accepts all five targets, and both Lean and NanoDa proof checks succeed. The full report is in [ci-verification.json](lean/palomar/EntryRepair/ci-verification.json). No Palomar submission or external review is claimed.

## Sources and attribution

1. J. Gramm, *Fixed-Parameter Algorithms for the Consensus Analysis of Genomic Data* (2003), §10.1.2. [Original thesis](https://d-nb.info/973911271/34).
2. P. Bonizzoni, R. Dondi, G. W. Klau, Y. Pirola, N. Pisanti, S. Zaccaria, *On the fixed parameter tractability and approximability of the minimum error correction problem*, CPM 2015, 100–113. [DOI](https://doi.org/10.1007/978-3-319-19929-0_9); [author-hosted full text](https://ir.cwi.nl/pub/23766/23766D.pdf). Theorem 6(2) supplies the external FPT result.
3. R. Cilibrasi, L. van Iersel, S. Kelk, J. Tromp, *The complexity of the single individual SNP haplotyping problem*, Algorithmica 49 (2007), 13–36. [DOI](https://doi.org/10.1007/s00453-007-0029-z); [author-hosted preprint](https://skelk.sdf-eu.org/algorithmica.pdf). Supplies the external gapless NP-hardness result.
4. P. Fouilhoux, A. R. Mahjoub, *Solving VLSI design and DNA sequencing problems using bipartization of graphs*, Computational Optimization and Applications 51 (2012), 749–781. [DOI](https://doi.org/10.1007/s10589-010-9355-1). Source of the fragment-graph reduction used here.

Authorship follows the repository's reference layout. AI agents prepared the formalization, research note, and checks at the user's direction. No author endorsement is implied.
