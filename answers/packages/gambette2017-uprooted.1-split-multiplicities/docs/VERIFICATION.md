# Verification record

**Result status: Claimed.** The unpublished manuscript gives a complete mathematical multiset characterization under the source's triangle-free one-nested conventions. The pinned Lean/Mathlib `v4.37.0-rc1` build, independent Lean/NanoDa comparison of all 29 original targets, and enforced whole-library/Solution axiom audit pass. The formal scope retains the explicit cactus/class and runtime boundaries in [SCOPE.md](SCOPE.md). No human peer review, source-author endorsement or Palomar registry submission is claimed.

## Integration review — 30 November 2026

The original PR [#194](https://github.com/vltanh/phylogenetics-open-questions/pull/194) head is `8c5ee821efb9bfd79836b092f7bbaf979521dce9`. All **74 original theorem headers** and all mathematical definitions/nonproof source are preserved. The independent Solution copies the complete library under a separate namespace and imports only Mathlib; Challenge contains the same definitions and headers with intentional placeholders. Static synchronization confirms all 29 selected targets and all 74 headers.

The repairs make the existing proof arguments elaborate on the pinned release: pass both endpoints explicitly to equivalence-closure monotonicity; use the current finite-set emptiness lemma name; unfold reachability where simplification needs the underlying relation; expose a let-bound shore before natural arithmetic; normalize natural-number casts in the incidence sum; and explicitly unfold the decoder before applying its recovery theorem. No target, graph hypothesis, definition, conclusion or mathematical proof route changed. The executable audit was repaired to use the library's import mode, pair each module with its own declaration data, and type its counter as a natural number.

The full dependency audit checks **361 library and Solution declarations** and rejects every dependency except `propext`, `Classical.choice`, and `Quot.sound`. Comparator independently accepts all **29 targets** with both the NanoDa and Lean default kernels. Challenge is never imported by the Solution.

Successful build/target-audit evidence is retained in batch 3524 (refreshed final package in batch 3525). Additional evidence is stored under `~/.local/state/agent-scratch/phylogenetic-pr-integration/split-multiplicities/`: `comparator.log`, `full-audit.log`, `target-fidelity.json`, `exact-checks.log`, `structural-checks.log`, and `triangle-checks.log`. The checked scripts are shipped; build products and scratch downloads are excluded from the archive.

## Literal graph checks

These standard-library Python commands were executed again during integration:

```sh
python checks/verify.py
python checks/structural.py
python checks/triangle_obstruction.py
python checks/network.py < checks/example.json
python lean/scripts/prepare.py --check
```

The independent graph checks pass for **1,021 canonical templates**, **2,082 contractions and reconstructions**, **eight full edge-subset profiles**, and **10,384 rejected multiplicity perturbations**. The structural check verifies **7,675 distinct bridge shores**, **918 literal cycle-port witnesses**, **1,255 nonempty vertex subsets**, and **245 small boundaries containing labels**, including one non-cactus example.

The template sweep constructs literal graphs from all leaf-labelled unrooted phylogenetic trees through six leaves and their eligible cyclic expansions; larger examples include up to six four-cycles sharing a hub. Small profiles independently enumerate all edge subsets rather than assuming the cactus bond classification. These checks supplement the unrestricted proof; they do not prove it by extrapolation. Python correctness and RAM costs are not formalized.

The separate triangle obstruction exhausts connected bipartitions of two explicit six-taxon graphs. Both have **18 bonds** and the same **nine splits with multiplicity two**, while their cycle ranks are three and four and their vertex counts are sixteen and fifteen. This establishes failure of a broader triangle-allowed uniqueness claim. The source excludes triangles, so it does not refute the submitted theorem. This observation is a checked scope example outside the Lean targets.

The example decoder reconstructs two four-cycles sharing a vertex, including the exact bridge contraction identified by its multiplicity data. Metadata validates against the official v0.4 schema. The refreshed six-page PDF is rendered and all pages inspected; no overfull boxes or undefined references remain. The archive builder verifies every payload byte and the manifest; caches, TeX intermediates and archive outputs are excluded.

## Source, literature and duplicate review

The [original paper](https://doi.org/10.1007/s11538-017-0318-x), Section 2.3.1, counts distinct minimal cuts, gives the R1/R2 moves and excludes cycles shorter than four. Corollary 2 supplies support recognition and uniqueness up to partial resolution; the paragraph immediately after it poses the multiset question. These conventions agree with the manuscript. Its canonical partial resolution and the local contraction proof cover nonbinary tree vertices, shared cycle vertices and the exclusion of pendant contractions.

The formal graph theorem counts actual bonds of actual quotient graphs. The degree/sparsity argument derives bridge-label injectivity; literal cycle-port data derive a second cut; and the decoder then derives the selected contractions. The published normal form, extraction of the cactus conditions, simultaneous-contraction class closure, the global leaf-labelled isomorphism interpretation and the RAM model remain explicit paper/background applications. No desired classification is hidden in a certificate hypothesis.

The source authors promised a separate multiset treatment. Targeted searches and review of the relevant network chapter of [Scholz's 2018 thesis](https://ueaeprints.uea.ac.uk/id/eprint/66952/1/Scholz-Final.pdf) did not identify that resolution. [Moulton–Scholz, Compatible split systems on a multiset (2022)](https://arxiv.org/abs/2203.04630) concerns trees on repeated input labels, a different model. No complete published solution of this exact minimal-cut multiset question was identified in the checked sources. This is a limited literature finding, not an exhaustive novelty or priority claim. The catalogue contains one canonical package for `gambette2017-uprooted.1`; the neighboring minimum-size support and level-two questions have different scopes.

## Credits

The original team wrote the mathematical draft, Lean sources and graph programs, with separate AI review of the graph proof and source. Integration independently compared the original paper, manuscript, model and formal targets, repaired compatibility without changing statements, and executed the build, audits, both kernels, literal graph checks and artifact refresh. Work was performed through OpenAI Codex; human peer review remains pending.
