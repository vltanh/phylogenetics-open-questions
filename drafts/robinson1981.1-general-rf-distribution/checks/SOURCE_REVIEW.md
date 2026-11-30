# Source review record

**Result: Claimed. Formal verification level: source-reviewed draft, uncompiled.**

The author checked the mathematical argument against the original Robinson–Foulds model and the classical all-resolution recurrence. An independent parallel research agent reviewed `Defs.lean`, `Splits.lean` and `Dynamic.lean`, concentrating on the product/isometry, the powerset involution, and the independent Boolean-choice specification versus the table recurrence. The review found no mathematical gap. Positive-weight state and degree bounds were checked separately.

The review also inspected relevant pinned Mathlib source declarations, including `Polynomial.sum_add_index`, `natDegree_monomial_le`, `finsetSum_coeff`, `coeff_monomial_apply` and `Finset.prod_one_add`. This checks intended API usage; it does not establish successful elaboration.

`verify_package.py` compares the shared definitions verbatim and all 13 target statement headers across the library, Challenge and Solution. It checks that only the registered Challenge statements have intentional holes, and that no custom axioms or admissions occur in the library or Solution. It also checks archive contents and file hashes when a bundle exists. The accompanying v0.4 metadata was validated against the available v0.4 JSON schema using PyYAML and jsonschema.

The compiled five-page PDF was rendered to page images and all pages were visually inspected for missing formulas, clipping and layout problems. The exact solver was checked against direct compatible-family enumeration and an independent union–find cut sum; details are in `results.json`.

## Interpretation boundary

The full paper uses the classical graph-to-split characterization, leaf-insertion enumeration and Hendy–Little–Penny interpretation of the cut polynomial. These are cited background, not graph-level Lean targets in this package. Operational arithmetic/bit complexity is a paper argument based on the finite state and degree bounds. The Python implementation has independent tests, without a verified compiler connection.

No Lean compiler, Lean kernel, axiom audit, Comparator or Nanoda check was run. No human review, external author endorsement or Palomar acceptance is claimed.
