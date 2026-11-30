# Credits and source provenance

The layout follows the requested reference package `fischer2025-perfect.3-fixing-taxon-extremum`: `docs/paper.tex`, `docs/paper.pdf`, a pinned Lean project, separate independent Challenge and completed Solution, strict Comparator configuration, metadata, synchronization script, and axiom audit.

The mathematical development builds on the existing repository package **fischer2023-balance.48-maximum-width**, credited to The-Anh Vu-Le at immutable commit **0960bcc7ac47dc7e28b8be676aaefecac5665507**:

https://github.com/vltanh/phylogenetics-open-questions/tree/0960bcc7ac47dc7e28b8be676aaefecac5665507/fischer2023-balance.48-maximum-width

The following required modules are vendored **byte for byte** under `lean/MaximumWidth/`: `Defs`, `Digits`, `Frontiers`, `Extremum`, `Classification`, `General`, `Recurrence`, and `Shape`. `docs/vendor-sha256.json` records their original relative paths and SHA-256 digests. Unused `Counting` and `Main` modules are omitted. The original definitions include some ancillary counting definitions; these remain unchanged to preserve provenance.

Credited mathematical inputs include the minimum-frontier theorem and constructor, binary digit identities and greedy inversion, basic width and arbitrary-tree facts, exact reversible profile coding, shape invariance, and the eight-leaf width-alignment obstruction. The new ratio obstruction uses that existing witness. These are not presented as newly discovered results.

The new `WidthHeight` modules prove exact-height feasibility, all intermediate leaf-budget realization, joint height–width attainment, the complete ratio formula and maximizers, the arbitrary-tree unique-star conclusion, and the ratio-specific recursion. They assume no unproved literature theorem as an axiom; prior lemmas used by the proof are included with their original proof terms. This statement concerns source contents, not a completed kernel dependency audit.

`checks/independent_profiles.py` was written independently by the coordinating agent during the same session, before reviewing the witness-construction implementation. It enumerates feasible internal-vertex counts per level, giving an independent verification route. The file is copied unchanged, and its SHA-256 appears in the provenance manifest. Its independence is between agent workflows, not independent human authorship.

The audit script adapts the reference package’s Lean axiom-collection pattern. Its import list includes every delivered proof module and Solution, excluding Challenge. The source project and these additions use Apache-2.0; see `LICENSE`.

The draft manuscript uses the repository maintainer’s author name to match the reference layout. The mathematical argument, code and manuscript were prepared by AI agents at the user’s request. No original problem author was contacted and no endorsement is claimed.
