# Allowed splits for incomplete supertrees from local attachment constraints

Given a nonempty profile of required binary source trees, choose any source on $C$ as backbone. If at most $w$ outside taxa can attach to any edge under the single-taxon tests, the minimum split pool representing all displaying binary trees has size at most $(2|C|-3)(2^{w+1}-1)$. It can be computed in $2^{O(w)}$ times a polynomial in the input size. Marking productive clusters prunes the nonempty filtered pool $Z$ in $O(|V|\,|Z|^2)$ time. Compatible profiles can force $2^w$ splits. For unrestricted quartet scoring, a polynomial construction preserving a global optimum would imply $\mathrm{P}=\mathrm{NP}$ even with one omission per source and complete quartet coverage.

Required sources must be displayed. Additional scoring sources may conflict. The construction gives no general approximation guarantee for noisy profiles and leaves statistical recovery and empirical scaling open.

Lean proves the split and placement results, enumeration and width bounds, projection, whole-source filtering, feasibility, pruning and root marking, the profile construction and quartet optimum transfer. The paper supplies graph interpretations, example observations, running times, complexity reductions and the RF barrier.

[Paper](../../../answers/packages/warnow2018.3-backbone-splits/docs/paper.pdf) · [Proof map](../../../answers/packages/warnow2018.3-backbone-splits/docs/FORMALIZATION.md)
