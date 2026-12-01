# Current verification and source fidelity

**Partial scope retained.** Partial for allman2017-statistically.1: a finite Bernoulli insertion/retention channel population inverse, supporting exact overlapping-window, two-leaf ambiguity and star results. General indel models and useful finite-sample phylogenetic estimation remain open.

The full pinned Lean 4.37.0-rc1 / Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` build passes in batch 7144; all **178 original targets** pass their axiom checks. Explicit `import all` lines cover all 21 library modules and Solution. The enforcing audit checks **1233 public/private/generated declarations**, permitting only `propext`, `Classical.choice`, `Quot.sound`. Actual con-ron verifies **18,614** exported declarations; NanoDa and Lean accept. Only independent Challenge specifications contain intentional placeholders. The original checker policy is byte-identical; the portable configuration enables both independent kernels.

## Repairs and original source

Faithful API, finite-sum, rewriting, equality-substitution and explicit-inference repairs preserve the original proof route. Uniform module/public exposure makes private/generated auditing possible. Observation receives reducibility metadata for dependent rewriting, and the original pure-edge conditional receives a local classical decision instance. The original 13 shared definition blocks are relocated unchanged into common Defs in standalone-Challenge order/context; former module interfaces import Defs. This prevents generated matcher/instance differences without changing types or equations or altering the checker. The source extractor now distinguishes theorem proof := from let-bound :=: five malformed generated Challenge/Solution headers were restored from their complete unchanged original library propositions. These five generated headers are not byte-identical to the malformed originals. All 279 original library theorem headers, all shared definition equations/types, toolchain/manifest/Lakefile and all 178 original target names/policy remain unchanged.

The [fidelity report](../checks/source-fidelity.json) separately records exact original library types and the five restored generated types. All 32 original mathematical theorem/lemma/proposition/proof environments across both TeX files are byte-identical. Verification prose/PDF and compiler packaging are refreshed. No extra mathematical assumptions, custom axioms or admissions were introduced.

## Paper route and formal boundary

Lean derives actual finite Bool-string laws and observed moments, lexicographic quotient hierarchy under the original structural route/context certificate, pure-path invariance, retained-edge indel inverses and normalized sign factors. Automatic structural-certificate construction, global edge-witness selection, classical additive-tree uniqueness and Python refinement remain outside Lean; the complete manuscript reconstruction theorem has no single full formal target. No single-growing-sequence consistency, TKF91 or general continuous-time result is claimed.

The route inventory identifies 49 principal declarations covering 15 of 16 paper environments. Twelve implicit/specialization dependency differences are recorded with source-specific reasons; one further difference is explained by route closure. `thm:tree` is explicitly unmapped rather than silently treated as formalized. See [paper routes](paper_routes.tsv), [recorded differences](route_differences.tsv) and [portable route output](../checks/integration-evidence/route-check.txt). This review preserves the original proof route and distinguishes local Lean inverses from the manuscript's full reconstruction composition.

## Independent checks and literature

The unchanged mathematical checkers pass: 82 channel cases/56,914 weighted strings/33,825 slot identities/1,872 inverse triples; 66 two-leaf cases/169,752 conditional strings/768 indel-label cases; 17 tree reconstructions/19,908 weighted strings/467 regressions/94 pair moments/164 indel parameters/94 paths/77 edges. They provide exact finite regression evidence rather than statistical performance guarantees.

The original catalogue and primary papers were reviewed. The original question concerns justified indel corrections to k-mer reconstruction. Existing centered-correlation reconstruction, heterogeneous indels, TKF91 joint identifiability and classical additive phylogeny remain credited. The final Xue–Legried–Fan 2026 full text was unavailable; accessible arXiv v2 supports the qualified comparison. No exhaustive priority certification or complete verified-literature answer is claimed. The same-ID catalogue review found no separate whole-contribution duplicate. [Source review](../checks/source-review.json).

## Reproduce

From `lean/`: `lake build`; `lake env lean scripts/Audit.lean`; `lake env lake comparator --config=../checks/integration-evidence/comparator-both.json`. From the package directory run the three `checks/verify*.py` scripts, `lean/scripts/sync_challenge.py --check`, `lean/scripts/audit.py` and `checks/verify_package.py`. The metadata audit uses the included official v0.4 schema and PyYAML/jsonschema. `lean/scripts/build_submission.py` produces a deterministic archive and checks byte parity. Prose logs have raw/portable SHA receipts; TSV empty columns are preserved.

The PR remains open and Partial. No catalogue changes, staging, commits, PR updates, human review, external submission or author endorsement are claimed.
