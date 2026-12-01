# Palomar review/submission package

The package is prepared for a subsequent formal checking and Palomar submission stage. **It has not been submitted, accepted, elaborated or kernel checked.** The requested workflow explicitly excluded Lean compilation.

## Entry points

- Challenge: `lean/palomar/CompleteCoverage/Challenge.lean`
- Solution: `lean/palomar/CompleteCoverage/Solution.lean`
- Comparator: `lean/palomar/CompleteCoverage/comparator.json`
- Metadata: `lean/palomar/CompleteCoverage/formalization.yaml`
- Pinned toolchain and dependency manifest: `lean/lean-toolchain`, `lean/lake-manifest.json`
- Axiom audit commands for the next stage: `lean/scripts/Audit.lean`
- Paper: `docs/paper.pdf` and `docs/paper.tex`
- Independent checks and recorded results: `checks/`
- Complete deterministic archive: `palomar-submission.zip`

Both independent Lean files import only Mathlib. They share the exact model definitions. The Challenge contains nine intentional target proof holes; the Solution contains their complete proof drafts and every required helper proof. Source generation is deterministic; the audit rejects stale files, additional imports, solution admissions or added axioms.

The comparator permits only `propext`, `Quot.sound` and `Classical.choice`. Actual transitive axiom dependencies remain unmeasured until Lean checking. The metadata states this explicitly. No conclusion is supplied as a custom axiom or assumed probability-model property.

## Next checking stage

1. Install the pinned Lean version and resolve the pinned dependency manifest.
2. Build the library and independent Solution, resolve any elaboration defects, and rerun the source audit after changes.
3. Execute `lean/scripts/Audit.lean`, inspect transitive axioms and run the comparator with the supplied configuration.
4. Rebuild the paper and recheck the theorem correspondence if any statement or proof changes.
5. Confirm maintainer authorship, novelty and venue requirements before external submission.

No Palomar account action, upload or external author contact was performed. The ZIP contains the full reviewable package, not a record of external acceptance.
