# Exact fixed-composition null distributions of optimal pairwise alignment scores

**Status: Claimed — finite exact algorithm, not asymptotic law or polynomial-time guarantee.**
Catalogue: needleman1970.1 (1970, Section 3, p. 446). Source https://doi.org/10.1016/0022-2836(70)90057-4.

The exact counting recursion treats one- and two-sided fixed-composition shuffles and arbitrary deterministic scoring. A compressed row-profile DP implements standard global alignment and LCS.

- [Draft paper (LaTeX)](docs/paper.tex)
- [Lean draft](lean/ExactNull/Main.lean)
- [Palomar package](lean/palomar/ExactNull/)
- [Reproduction](checks/verify.py): python3 checks/verify.py. 450 tests passed.
- [Prior work audit](LITERATURE.md)

| Paper | Lean |
| --- | --- |
| Theorem 1 | ExactNull.count_exact |
| Theorem 2 | ExactNull.count_total |
| Theorem 3 | ExactNull.both_exact, ExactNull.both_total |
| Theorem 4 | ExactNull.oracle_exact |

The counting proof is uniform in all finite lengths. The standard row recurrence, complexity discussion and Python code are not Lean-certified. The draft was matched to the paper's counting arguments, with no intended placeholders in the solution; **not compiled or kernel checked**. The Palomar challenge intentionally has sorries. The package uses the reference layout and pinned Lean version. Run cd lean && lake update && lake build before submission. No independent peer review.
