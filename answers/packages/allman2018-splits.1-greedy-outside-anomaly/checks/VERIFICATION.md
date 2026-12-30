# Exact computational checks

[Verification](../VERIFICATION.md) gives the commands. The calculations use Python fractions. Leaf masks for a, b, c, d, e, f are successive powers of two beginning with 1.

[verify.py](verify.py) propagates the finite forest distribution by ordered pair choices. An independent restriction to each possible rooted target reconstructs the [unrooted law](certificate.json) after forgetting the root. The zero-length limit checks the above-root population.

[rooted.py](rooted.py) computes the [rooted law](rooted.json) and filters merger steps by possible target clades. It derives sequence probabilities by solving the triangular differential equations for the pure-death process with a fixed pair at each step. This checks the closed-form partial fractions used by the forest calculation.

[verify_grafts.py](verify_grafts.py) uses the differential-equation recursion for the unrooted case as well. It compares both complete tables against the rational values in Lean and the universe of compatible triples. It checks the sharp total variation transfer and point contamination. It then replaces a by a cherry on an added branch of survival 1/1000, enumerates the full enlarged laws, verifies the joint success identities and checks every decisive comparison.
