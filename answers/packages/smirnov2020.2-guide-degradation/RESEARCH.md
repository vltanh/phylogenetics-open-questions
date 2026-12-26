# Source results and scope

[Smirnov and Warnow (2020)](https://doi.org/10.1186/s12864-020-6605-1) define the unblended merger problem in Definition 3. Theorem 2 gives the GTM optimality guarantee. The discussion on pages 14–15 separates the current decomposition tree from a fixed guide and asks how much error the latter can cause. The authors describe a caterpillar thought experiment with random attachments. The draft gives a deterministic worst case. The consistent pipeline of Theorem 3 uses the starting tree as the guide.

[Tabatabaee, Sarker and Warnow (2022)](https://doi.org/10.1093/bioinformatics/btac224) relate clade distance to twice the distance between root edges in Supplementary Section S5, Lemma 1. Applied to the attachment edges in each of two blocks, this gives the distance identity in Section 2. The direct split proof specifies the representation used by Lean.

[Robinson and Foulds (1981)](https://doi.org/10.1016/0025-5564(81)90043-2) compare trees by split differences. A binary unrooted tree on $n$ leaves has $n-3$ internal splits. The normalization in the GTM paper divides the symmetric difference by $2n-6$.

The witness in Section 5 uses complete agreement on every block and disjoint nontrivial split sets on the full leaf set. Its guide is a feasible unblended merger because consecutive blocks can be joined by subdividing endpoint pendant edges. The optimality guarantee therefore applies without any tie convention.
