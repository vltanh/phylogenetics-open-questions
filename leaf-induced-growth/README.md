# The exponential growth constant for leaf-induced shapes of a rooted binary tree

For an unlabelled rooted binary tree, choose any nonempty set of leaves, take their connecting subtree, and suppress vertices with one child. Let $S(n)$ be the largest number of different resulting shapes that a single tree on $n$ leaves can realize. Then

$$
\lim_{n\to\infty} S(n)^{1/n} = 65^{1/10}.
$$

This determines the exponential base asked about in Problem 5.2 of Clifton et al. The proof gives $S(n)+1\le (32/49)65^{n/10}$ for $n\ge10$. A path with a repeating ten-leaf arrangement of side branches realizes at least $65^t$ shapes with $10t+7$ leaves. [Paper (PDF)](paper/subtree_growth.pdf) · [LaTeX source](paper/subtree_growth.tex) · [Original problem](https://doi.org/10.1016/j.ejc.2024.104076)

## Formal statement

The statement of record is `LeafGrowth.exact_growth`. The Challenge defines binary hosts, their leaf counts, a canonical code for unordered shapes, and the set of restricted shapes. At a fork, a nonempty sample falls entirely on one side or meets both sides. This gives the three sets in `merge`. Sorting the two child codes before pairing them identifies exchanges of siblings. The supremum in `extremal` expresses the finite maximum for each positive leaf count. [Challenge](Challenge.lean) · [Solution](Solution.lean)

| Proof step | Lean source |
| --- | --- |
| In a block with side branches of sizes 1, 2, 1 and 6, select 65 prefix-free words. Decode their concatenations from the induced shape. | [Lower construction](Growth/Lower.lean) |
| Bound the effect of attaching an arbitrary small side branch on every weighted count. | [Attachment and split inequalities](Growth/Weights.lean) |
| Check the 24 weight rows and the complete list of 94 small profiles, including every allowed transition. | [Data](Growth/Data.lean) · [Completeness](Growth/Small.lean) · [Transitions](Growth/Transitions.lean) |
| Use a small profile as the continuing branch whenever its 24 inequalities hold. Check the remaining 26 profiles in pairs. | [Partition](Growth/BasePartition.lean) · [Finite base](Growth/BaseCases.lean) |
| Induct on the host and take real nth roots of the finite estimates. | [Upper induction](Growth/Upper.lean) · [Limit](Growth/Limit.lean) |

## Why the ten-leaf period works

Section 3.1 of the paper proves by hand that the period is optimal among all
spines whose side branches are a leaf, a cherry, or the specified six-leaf
tree. Between six-leaf branches, a run of leaves and cherries gives an integer
product. The best product explains the four intervening leaves in the period.
Lean checks the gap arithmetic, the associated word count, and its application
to tree shapes. The unrestricted upper bound uses the finite certificate.
[Hand argument (PDF)](paper/subtree_growth.pdf) · [Lean proof](Growth/Spine.lean) · [Interactive diagram (download and open in a browser)](paper/phylogenetic-growth.html)

## Reproduce

From this directory, with the toolchain specified in `lean-toolchain` available through Elan, run

```sh
lake exe cache get Mathlib.Tactic Mathlib.Analysis.SpecialFunctions.Pow.Continuity Mathlib.Data.Nat.Pairing Mathlib.Data.Finset.Prod
lake build
lake comparator --config comparator.json
python3 paper/verify_exact_growth.py
```

The Challenge has one deliberate statement hole for Comparator. The Solution proves the corresponding theorem. The finite certificates use Lean kernel reduction. The standalone Python checker takes a different route, enumerating the 4,372 unordered base trees directly and testing 104,928 integer inequalities. The paper and either verification can be read independently.

To rebuild the PDF, run `pdflatex subtree_growth.tex` twice in `paper/`.

## Palomar and authorship

The selected project is `leaf-induced-growth` and the repository-relative Comparator configuration is `leaf-induced-growth/comparator.json`. The configuration selects one theorem and enables NanoDa. The root license is Apache-2.0. The-Anh Vu-Le (`vltanh`) is the responsible maintainer. OpenAI Codex developed the argument and certificate and wrote the manuscript and Lean implementation under the maintainer's direction. [Formalization metadata](formalization.yaml) · [License](../LICENSE) · [Palomar submission requirements](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
