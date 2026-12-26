# Verification record

**Status: source-reviewed proof draft, uncompiled.** This record distinguishes exact computations and source review from Lean kernel acceptance.

## Mathematical and source review

The concrete Needleman–Wunsch recursion is defined in `lean/UPSGauge/Main.lean`; its finite upper-bound and attainment proofs support every later optimization claim. No optimal-score oracle, assumed partition inequality, custom axiom, or biological assumption is introduced. The source's singleton is reoptimized. Existing padding gaps are erased before each call, an explicit convention absent from the publisher pseudocode.

The strict reversal has positive full optima in both scoring systems, conventional score signs, actual emitted words, and a separate legal three-row MSA construction. The zero-optimum case is handled by proving that the positive-numerator branch is unreachable, rather than assigning meaning to a numerical `0/0`. The projected deficit's exact certification class is proved in both directions.

The parent research agent independently inspected the original article's Algorithm 7 and reviewed the proof strategy. Two sibling agents independently reviewed the NW attainment, partition-shift and deficit bounds, exact certification class, and concrete three-row construction; neither found a substantive blocker. No reviewer compiled Lean. Source review cannot establish elaboration or kernel acceptance.

## Executed exact checks

`python checks/verify.py` passed, using Python's exact rational arithmetic:

| Check | Cases |
|---|---:|
| NW optima versus exhaustive alignment enumeration, binary words of length at most two | 48 |
| Complete candidate alignments of those words | 312 |
| Consumed-residue shifts and direct/table partition agreement | 1,248 |
| Projected-deficit and regret bounds, including zero equivalence | 1,248 |
| Insertion of pairwise double gaps at every candidate position | 1,264 |
| Literal witness subproblems versus independent enumeration | 87 |
| Executable multirow lifts, row counts 2 through 20 | 190 |

The checker also exhibits a single-column false zero certificate when a substitution scores below its split indels. The arbitrary-row-count sweep is an additional implementation check, not an extra paper theorem. See `checks/verification.json` for the machine-readable receipt.

`python checks/package_audit.py <official-v0.4-schema.json>` passed. It checks 39 target signatures, 31 exact concrete definitions and their separate source-hash manifest, complete independent Solution replay, zero source/Solution admissions, intentional Challenge holes only, Comparator configuration with no definition holes, immutable dependency revision hashes, and official v0.4 metadata validity. The schema was read at repository commit `99c678e569c7c4c0772db297c5ddd5e4c9b6322e`. See `checks/package_verification.json`.

The manuscript was rendered twice with pdfLaTeX to resolve references. The parent agent visually checked all five pages for readability and clipping; citation-box and theorem/table grouping polish was applied afterward. No Lean process was run.

## Not executed or certified

Lean compilation; kernel checking; runtime `#print axioms`; Comparator; NanoDa; external Palomar submission; human peer review; validation of the historical implementation; biological accuracy; exhaustive publication-priority verification.

`Challenge.lean` deliberately has 39 `sorry` placeholders. `Solution.lean` imports only Mathlib and replays the full concrete proof source under the independent challenge namespace. It never imports the Challenge or borrows its placeholders. The source and Solution have no `sorry`, `admit`, custom `axiom`, `unsafe`, or `native_decide` declarations. Standard logical axioms are permitted in the Comparator configuration; actual theorem axiom dependencies remain unexecuted.

## Reproduction

From this question directory:

```sh
python checks/verify.py
python lean/scripts/sync_interfaces.py
python checks/package_audit.py /path/to/formalization-schema/schema/v0.4.schema.json
python checks/make_submission.py
```

The exact checker and archive builder use the Python standard library. Optional official-schema validation additionally needs PyYAML and jsonschema. Regenerating targets requires keeping metadata statement entries synchronized; the source audit checks that synchronization.
