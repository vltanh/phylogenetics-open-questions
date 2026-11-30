# Palomar submission package

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`: a manuscript in `docs/`, a Lean project, an independent Challenge with the shared definitions, a Solution importing the proof library, a Comparator configuration, metadata, and an axiom audit script.

## Prepared inputs

| Input | Path |
| --- | --- |
| Project root | `lean/` |
| Toolchain | `lean/lean-toolchain` |
| Dependency pin | Mathlib `v4.37.0-rc1` in `lean/lakefile.toml` |
| Dependency lock | `lean/lake-manifest.json`, preserving the reference project's exact dependency commits |
| Challenge | `lean/palomar/NNIParsimony/Challenge.lean` |
| Solution | `lean/palomar/NNIParsimony/Solution.lean` |
| Comparator config | `lean/palomar/NNIParsimony/comparator.json` |
| Formalization metadata | `lean/palomar/NNIParsimony/formalization.yaml` |
| Draft paper | `docs/paper.tex` and `docs/paper.pdf` |

All targets have identical theorem signatures in the Challenge and Solution, and the independent Challenge carries the definitions verbatim. Proof holes occur only in the Challenge as intentional task placeholders.

## Current status

**Prepared for submission as an explicitly uncompiled draft.** Source and mathematical review, exact finite checks, and package consistency checks have been performed. No external Palomar submission has been made. No successful Lean build, Comparator run, NanoDa run, or kernel axiom audit is claimed.

The Comparator permits only `propext`, `Quot.sound`, and `Classical.choice`. The proof sources add no axioms; the actual transitive kernel axiom list remains to be measured after compilation.

## Reproducible source checks

From the question directory:

```bash
python checks/verify.py
python checks/global_verify.py
python checks/source_audit.py
```

The second command checks shared definitions, theorem-signature correspondence, proof-hole isolation, local import coverage, and all declared submission targets. It writes `checks/source-audit.json`; it does not invoke Lean.

## Optional downstream compilation and audit

These commands are instructions for later validation; they were not executed during preparation:

```bash
cd lean
lake update
lake build
lake env lean scripts/Audit.lean
```

Then run the Palomar Comparator against `palomar/NNIParsimony/comparator.json` with the environment's supported invocation. The configuration enables NanoDa for that future run. No undocumented CLI command or service acceptance is assumed here.

The submission's mathematical scope is recursive Fitch scores on actual rooted binary subtrees and their NNI reconnections, plus global comparisons between actual complete character lists. The 37 targets include the derived full score histogram, global cumulative bound/equality, and nonincreasing-weight bound/equality. Character-list matching is an arbitrary bijection, so common taxon labelings are included. Classical Fitch optimality supplies the link to the graph-minimum definition in the paper; it is disclosed as background rather than inserted as an axiom.

## Review notes

The manuscript, proof drafts, and independent checker were reviewed by cooperating agents. Source review included the pinned Mathlib APIs used for binomial coefficients, polynomial coefficients, convolution support, recursion, polynomial additive functionals, finite sums, and cutoff rearrangement. The lexicographic recursive proof in `Forests.lean` and arithmetic elaboration in `Path.lean` are natural first places to inspect if the first build requests adjustments. No human review is claimed.
