# Palomar draft

Challenge and Solution expose identical statements in the same namespace. Challenge copies the definitions verbatim from the library. Solution imports the paper-aligned proof draft. Challenge placeholders are intentional. The solution has no explicit sorry, but has not been compiled or kernel checked. These statements cover the finite-set search and the signed compression lemmas, not the concrete genome routing correspondence, unsigned compression, or time-complexity accounting. Do not submit as a complete formalization until those bridges and checks are complete.

Run `lake build` from lean/ to check the library; run the Palomar comparator using comparator.json and the separate challenge/solution modules. Audit the listed theorems with `#print axioms`.
