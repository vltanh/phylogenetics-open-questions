# Exact finite diagnostics

Run \`python3 checks/verify.py\` with Python 3 and standard library only.

An independent enumeration of every unlabelled rooted binary shape at \(n\le18\) (56,011 shapes at \(n=18\)) verifies the primitive induced \(E_5\) recurrence, the energy identity and the sharp upper envelope. An independent dynamic program computes exact maximizing counts up to \(n=500\) and verifies both infinite-subsequence formulas at all tested values.

Checks also confirm at \(n=8\) there are 3 maximizing unlabelled shapes, and at \(n=16\) there are 6. This is **not** a proof for arbitrary \(n\), and does not run Lean, Comparator or NanoDa.
