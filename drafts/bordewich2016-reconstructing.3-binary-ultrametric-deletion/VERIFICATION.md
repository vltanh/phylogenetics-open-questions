# Verification record

**Result: Claimed.** The pinned Lean build and local axiom audit passed for all 39 Solution targets.

## Mathematical and source review

Three research agents and the coordinating agent divided the work between the explicit reduction, the actual finite-network obstruction, the constructive binary tree, the tree-to-network representation bridge, and independent review. The final Main linkers and paper were reviewed separately from their authoring agent.

Review checked the following material issues:

- The original data are entire sets of simple up-down path lengths; existence of one matching path would be a different problem.
- The necessary ultrametric inequality is derived from actual finite DAG paths and a proved parent/LCA construction. It is not assumed in the realization predicate.
- The constructive hierarchy has strictly increasing coalescence heights. Every tree arc is positive; no zero-length binary resolution of a multifurcation is used.
- The bridge constructs an actual finite DAG and proves exact equality of all path-length sets. It supplies unique parentage, complete terminal labelling, exact binary degrees and the tree-child property.
- Both budget-equivalence endpoints use actual graph realizations. The intervening-class theorem needs admission only of positive binary witnesses with at least two leaves, so no singleton-network convention is hidden.
- The graph is nonempty precisely when the full constructed matrix fails realization, preserving the catalogue's promise.
- The 2015/2017 paired-point reduction and the 2006 different-model hardness theorem are credited explicitly. The conditional approximation consequence states its Unique Games assumption.

Source review compared the used finite-cardinality, iteration, finite-maximum and list-path APIs with the pinned Mathlib sources. It corrected an outdated use of `SimpleGraph.symm` to the current `adj_symm` API. Inductive path endpoints, subtype labels, finite vertex instances, real/rational/natural casts and target application arguments were checked manually. No remaining mathematical defect was found by that review. The pinned build and axiom audit check the elaborated proofs.

## Independent exact finite checks

`python3 checks/verify.py` passed. `checks/results.json` records the run.

| Check | Count |
| --- | ---: |
| All labelled simple graphs on 2–5 vertices | 1,098 |
| All associated taxon deletion sets | 1,065,504 |
| Explicit positive binary tree witnesses from vertex covers | 13,222 |
| Retained ultrametric subsets examined | 438,341 |
| Retained subsets passing the positive-binary triple criterion | 436,446 |

The checker independently computes vertex-cover optima, exhausts all deletions, verifies integer bounds and strict triangle inequalities, checks every successful deletion projects to a cover, and constructs actual trees for every cover. It sums rational arc lengths to verify the full retained distance matrix. Ultrametric and positive-binary deletion optima both equal Vertex Cover in every case; the retained-size/independent-set equality is checked too.

Finite enumeration supports regression and catches small counterexamples. It does not prove the all-order statements or inspect every possible realizing network.

## Interfaces, metadata and source scans

`lean/scripts/sync_palomar.py --check` checks **37 literal fixed definitions and 39 exact theorem headers**. The Challenge is independent and imports only Mathlib. It preserves the original definition namespace so the independently rebuilt inductive types have the intended qualified names. The Solution imports the proof library and restates the exact headers.

`checks/validate_package.py` checks all nine Lean proof/interface/audit files, source admission counts, independent imports, target inventories, the official metadata schema, axiom-audit coverage and pinned dependencies. There are no source admissions outside the Challenge's 39 deliberate target holes, and no custom axiom declarations or unsafe/native-decide shortcuts in the proof sources.

The included official v0.4 schema snapshot has SHA-256:

```text
25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce
```

The manifest pins Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The executable audit checks the kernel declaration dependencies.

## Lean build and axiom audit

The six library modules and the independent Challenge and Solution built with
Lean `v4.37.0-rc1`. All 39 target statements retain the original theorem
headers. The Challenge has the 39 intentional placeholders. The library
and Solution contain proof terms.

Running `lake env lean scripts/Audit.lean` checked 697 declarations with only
`propext`, `Quot.sound`, and `Classical.choice` permitted. The finite formal
scope includes the actual DAG singleton obstruction, positive binary construction,
exact path-set bridge, and vertex-cover budget and optimum identities. The
manuscript supplies the literature-based complexity consequences.

Lake Comparator accepted all 39 targets using its default Lean kernel. The
local run used a temporary configuration with NanoDa disabled because
`nanoda_bin` was unavailable. The distributed configuration enables NanoDa.

The [singleton supplement](singleton-extension/) builds separately and its three
finite obstruction targets passed a local axiom check. Its rational matrix and
multivalued obstruction tests also reproduced their recorded counts.

## Paper and archive

The manuscript was rendered and checked alongside its source. The final review checks formulas, references, line wrapping and page boundaries. `docs/PAPER_LEAN_MAP.md` identifies the exact formal coverage and the cited complexity consequences outside the finite theorem language.

`checks/package.py --check` verifies the complete source manifest, archive member list and contents, ZIP CRCs, fixed timestamps and archive checksum. The ZIP includes the paper PDF/TeX, all proof and interface sources, pinned project files, source audit, check code/results and handoff instructions. It excludes compilation caches and temporary LaTeX outputs.
