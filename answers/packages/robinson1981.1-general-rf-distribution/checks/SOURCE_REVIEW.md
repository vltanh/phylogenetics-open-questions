# Source review record

**Claimed result with 13 locally kernel-checked Lean targets.**

The author checked the mathematical argument against the original Robinson–Foulds model and the classical all-resolution recurrence. An independent parallel research agent reviewed `Defs.lean`, `Splits.lean` and `Dynamic.lean`, concentrating on the product/isometry, the powerset involution, and the independent Boolean-choice specification versus the table recurrence. The review found no mathematical gap. Positive-weight state and degree bounds were checked separately.

The review also inspected relevant pinned Mathlib source declarations, including `Polynomial.sum_add_index`, `natDegree_monomial_le`, `finsetSum_coeff`, `coeff_monomial_apply` and `Finset.prod_one_add`. The repaired proofs compiled with those pinned APIs.

`verify_package.py` compares the shared definitions verbatim and all 13 target statement headers across the library, Challenge and Solution. It checks that only the registered Challenge statements have intentional holes, and that no custom axioms or admissions occur in the library or Solution. It also checks archive contents and file hashes when a bundle exists. The accompanying v0.4 metadata was validated against the available v0.4 JSON schema using PyYAML and jsonschema.

The rebuilt PDF was rendered and inspected. The exact solver matched direct compatible-family enumeration and an independent union–find cut sum. A second replay enumerated literal legal vertex splits and their inverse contractions, and matched shortest-path histograms for every reference through five taxa and twelve six-taxon references. [Recorded split-family results](results.json)

## Interpretation boundary

The full paper uses the classical graph-to-split characterization, leaf-insertion enumeration and Hendy–Little–Penny interpretation of the cut polynomial. These are mathematical arguments in the manuscript. The manuscript also derives arithmetic and bit complexity from the finite state and degree bounds. The Python implementation has independent exact tests.

The pinned build, axiom inspection, and local Comparator passed. All 13 Solution targets depend only on `propext`, `Classical.choice`, and `Quot.sound`. Local replay used the default Lean kernel because NanoDa was unavailable.
