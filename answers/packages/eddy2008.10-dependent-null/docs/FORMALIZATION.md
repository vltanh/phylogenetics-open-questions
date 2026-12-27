# Lean scope

The Lean project proves normalization and positivity of the switching-and-copying word law, and equality of homogeneous Markov weights inside a type. The Markov result applies to finite weighted mixtures and integration against a mixing measure. The transition product follows from identifying the recursive prefix update with each consecutive word window.

The suffix results prove exact summation and componentwise envelopes given finite sets of legal suffixes. The tail results prove the cross-product tests, the mass interval for a partition into accepted, rejected and unresolved completions, validity for any pointwise upper certificate, and the conditional e-value inequality. Zero-null-mass outcomes contribute zero to the expectation. The alternating-mass ratio is also formalized.

The manuscript supplies the Euler-trail determinant and the traversal that constructs the three-way partition. Conditional optimality, expected false-positive counts across comparisons, and the complexity bounds are manuscript results.

Run `python3 checks/verify.py` and `python3 checks/independent.py` from the package directory. In `lean/`, run `lake build`, `lake env lean scripts/Audit.lean`, and `lake comparator --config=palomar/DependentNull/comparator.json` in a Comparator environment. The solution uses `propext`, `Quot.sound`, and `Classical.choice`.
