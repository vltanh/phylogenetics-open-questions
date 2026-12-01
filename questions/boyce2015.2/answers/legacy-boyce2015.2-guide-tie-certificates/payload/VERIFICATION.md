# Verification record

**Partial research result; complete proof source reviewed without compilation.**
Executable checks, source correspondence and rendered-document review are recorded
separately below. None constitutes Lean kernel verification.

## Executed checks

- `python checks/verify.py` passed **1,784 exhaustive small integer matrices**, **120 additional rational matrices**, **3 larger certificate replays**, and **4 named regressions**. The independent oracle enumerates alternative guide hierarchies. The replay checker computes distances directly from the original leaf matrix rather than trusting the detector's weighted-update recurrence. Results are in `checks/verification.json`.
- `python checks/profile_witness.py` examined **22,166 literal complete monotone paths** across twelve profile merges. Every merge has a unique optimal path under the specified cross-profile score. The stable triple has one final alignment across its three guides; the unstable triple has two. The six intermediate/final score pairs are `(3,6), (3,6), (3,6), (3,4), (3,4), (2,4)`. Results are in `checks/profile-witness.json`.
- An independent reviewing agent reran the profile helper functions without rewriting the report and reproduced all path counts, scores, uniqueness checks and final-output counts.
- `python lean/scripts/sync_palomar.py --check` passed for **30 target declarations**. It checks the independent Challenge definitions and signatures, complete Solution proof-source replay, and comparator target list against the library sources. It found no implementation/Solution admissions, custom axiom declarations, `unsafe`, or `native_decide`. The Challenge alone contains 30 intentional target placeholders.
- The formalization metadata passed the vendored official **v0.4** JSON schema. Its eight numbered paper claims, including supporting declarations, map to exactly the same 30 comparator targets.
- Three internal agents reviewed the mathematics and source correspondence. Reviews covered literal average-link updates, strict persistence and swapping, stripping, collision atomicity, the necessity argument, complete path enumeration, actual profile scores, the bridge to arbitrary optimal paths, and the distance-only classification obstruction. Relevant Lean and Mathlib API declarations were inspected at the pinned sources. This was agent review, not human expert review.
- The coordinating agent compiled the **six-page paper PDF** with pdfLaTeX, rendered it, and visually inspected every page. The final font fix uses `lmodern`. No unresolved-reference, LaTeX or layout warning remained; mathematical text and tables were legible without clipping.

## Submission archive checks

`python checks/package.py` runs static source synchronization and official-schema
validation before creating `submission.zip`, `payload-manifest.json`, and
`SHA256SUMS`. It checks that the metadata's primary and supporting declarations
cover exactly the comparator's 30 targets. The archive uses fixed timestamps,
sorted names and fixed file permissions. Paths are relative to the question root;
the submission `source_dir` is `lean`.

`python checks/package.py --check` verifies the exact payload member set, every
archived file's bytes, the manifest and both recorded checksums. Generated
archives/manifests, Python caches, LaTeX intermediates, temporary files and `.lake`
are excluded from the payload. Rebuild and rerun this check after changing any
source or adding repository documentation. The resulting archive digest is
recorded in `SHA256SUMS` rather than duplicated here.

## Not executed

**Lean compilation or elaboration, kernel checking, executed axiom inspection,
Comparator, NanoDa, external Palomar submission, and acceptance have not been
performed.** The source may require elaboration repairs during submission
validation. Static absence of admissions is not a claim of machine verification.
The permitted standard axioms listed in the submission metadata are permissions,
not an executed transitive axiom inventory.

## Fidelity boundaries

- The general theorem compares unranked binary UPGMA clade sets for exact finite symmetric rational data. It permits arbitrary nonempty disjoint starting blocks and does not require nonnegative entries or a triangle inequality. The CLI deliberately accepts the conventional narrower domain: a nonempty nonnegative symmetric matrix with zero diagonal, initialized at singleton blocks.
- All globally minimal pairs are permitted in the mathematical model. A selected run is audited at its actual states. The proof does not assume an abstract confluence theorem, and it does not infer that every tie resolution is implemented by input permutation in any particular aligner.
- Distinct clade hierarchies remain distinct; zero-length edges are not contracted. The result does not claim uniqueness of the chronological order of disjoint merges.
- The profile witness uses the three specified canonical first-pair guide orientations. Its path predicate preserves all existing profile columns, charges terminal residue–gap comparisons, and scores every cross-profile row pair. The optimal-output predicate quantifies arbitrary legal optimal paths at both merges, rather than fixing the certified candidate paths by definition.
- The two triples have identical lengths, compositions and unigram-count distance matrices under the displayed fixed procedure. This establishes the stated finite distance-only obstruction, not a characterization of named aligner defaults or arbitrary scoring procedures.
- The heap implementation, its operation bounds and Python-to-Lean program refinement are not formally verified. Exhaustive finite and replay checks provide separate implementation evidence; they do not replace the unrestricted proof.

The full paper-to-Lean mapping is in `docs/theorem-map.md` and
`lean/palomar/GuideTies/formalization.yaml`.
