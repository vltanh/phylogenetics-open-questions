# Verification record

[Lean 4.37.0-rc1](../lean/lean-toolchain) and its [pinned dependencies](../lean/lake-manifest.json) compile the proof library and exported Solution. The [axiom report](axiom-audit.txt) lists the dependencies of library results and their exported counterparts. The proof audit checks all declarations of the local library and Solution. The exported statements pass Comparator with the default Lean kernel, verified Con-Ron and NanoDa.

[Independent tests](../checks/verify.py) reconstruct all soft subsets directly from clades. For the represented families they compare the compact decomposition, minimum weight and tie rule, every greedy choice, and the identities of forced merges with a dynamic program over unrestricted legal choices. The checks cover all unordered pairs with repetition through five leaves, small families with additional trees and seeded larger instances. They test a deep comb and walk minima against literal interval scans.

The [partial-map and literal tree checks](../checks/check_minimum.py) and [sequence checks](../checks/independent_sequences.py) compare component searches, literal sibling choices and contraction optima against their [minimum](../checks/check_minimum.json) and [sequence](../checks/independent_sequences.json) regression data. See the [proof map](FORMALIZATION.md) and [commands](../VERIFICATION.md).
