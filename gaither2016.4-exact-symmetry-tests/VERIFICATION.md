# Verification record

## Completed checks

The mathematical draft and source were reviewed by the authoring agent and separate collaborating agents. The source review used Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` (`v4.37.0-rc1`). In particular, the independent review checked the finite rank proof, the product-law/invariance bridge, averaging with stabilizers, the vector multiplicity recurrence and actual sign correspondence, the folded-binomial polynomial and its actual grouped-data interpretation, and the zero-vector tail ratio.

Pinned APIs inspected include `Finset.exists_min_image`, `Equiv.sum_comp`, `List.count_map_of_injective`, `Finset.sum_fiberwise_of_maps_to`, `Fintype.prod_sum`, `Fintype.sum_prod_type`, `Fintype.sum_bool`, `Fin.sum_univ_succ`, `Finset.prod_pow_eq_pow_sum`, and `Polynomial.finsetSum_coeff`. Review fixed local classical instances needed in Pi-indexed theorem statements, the natural/integer inequality coercion in the endpoint count, and an explicit argument to the finset cardinality/universe lemma.

`checks/verify.py` uses independent actual-data enumeration, not just re-evaluation of the vector recurrence. It passed:

| Check | Cases |
|---|---:|
| Every binary three-singleton-locus dataset: direct swap enumeration, vector DP, site convolution | 4,096 |
| General alphabets and all six taxon swaps | 30 |
| Actual datasets under heterogeneous symmetric product laws | 8,704 |
| Exact attainable p-value thresholds checked for size | 8 |
| Complete loopless graph encodings on up to five vertices | 1,099 |
| Actual randomized graph alignments compared with `2 × cut` | 33,866 |
| Linked repeated-site lengths | 12 |
| Zero-locus invariance cases | 5 |

A separate agent wrote `checks/independent_review.py` directly in terms of four-taxon pattern counts. It passed 48 locus histograms, 46 site histograms, 240 orbit-size inequalities, 63 nonempty graphs on four vertices with 1,008 actual-alignment cut comparisons, the linked five-site example, and seven sharp p-value floor examples. Its default import path was changed to package-relative; its checking logic was preserved. The executed-check counts are recorded in `checks/verification_results.json`.

The static package audit checks the 24 literal Challenge/Solution signatures, literal shared definitions, the Challenge's independent Mathlib-only import, absence of proof holes/custom axioms in the library and Solution, pinned dependencies, exact audit-module coverage and official v0.4 metadata-schema validity. The PDF was built with LaTeX and rendered for visual inspection. The deterministic archive contains a per-file SHA-256 manifest.

## Precise limits

**No Lean compiler was run.** `source-reviewed` means mathematical, API and declaration review; it does not mean kernel-verified. `lake build`, `scripts/Audit.lean`, Comparator and NanoDa are prospective checks. The axiom dependency list is therefore not reported as an executed result. The supplied audit rejects any dependency beyond `propext`, `Classical.choice` and `Quot.sound`, including an accidental `sorryAx`, when eventually run.

Only the independent Challenge contains 24 intentional `sorry` target holes. All library and Solution proofs are supplied. The declaration `groupSignsEquiv` is a genuine explicitly constructed equivalence, with its inverse laws proved in the shared definitions; it does not assume the desired randomization distribution.

The finite test controls size for the explicitly stated locus law, and does not formalize the continuous-time coalescent/substitution mechanism. The formalized MAX-CUT bridge is the actual alignment identity and threshold witness equivalence. Complexity-class definitions, the externally cited NP-completeness of Simple MAX-CUT, time/bit complexity and refinement of the Python implementation are outside the Lean proof boundary. No original author or human reviewer has endorsed the result.

## Reproduction

The CLI and enumeration scripts need Python's standard library only. Static schema validation additionally uses `PyYAML` and `jsonschema`.

```sh
python3 checks/verify.py
python3 checks/independent_review.py
python3 checks/audit_sources.py
python3 lean/scripts/sync_targets.py --check
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=docs docs/paper.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=docs docs/paper.tex
python3 checks/package.py
sha256sum -c SHA256SUMS
sha256sum -c PALOMAR_ARCHIVE.sha256
```

Re-running `checks/package.py` without changing its inputs produces the same ZIP bytes. PDF rebuilds may change PDF metadata, and therefore checksums, even when the typeset mathematics is unchanged.
