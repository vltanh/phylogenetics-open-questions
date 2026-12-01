# The exponential growth constant for leaf-induced shapes of a rooted binary tree

For an unlabelled rooted binary tree, choose any nonempty set of leaves, take their connecting subtree, and suppress vertices with one child. Let $S(n)$ be the largest number of different resulting shapes that a single tree on $n$ leaves can realize. Then

$$
\lim_{n\to\infty} S(n)^{1/n} = 65^{1/10}.
$$

In fact $S(n)=\Theta(65^{n/10})$. This answers catalogue question clifton2025.3 and improves both bounds requested in Problem 5.2 of Clifton et al. The proof gives $S(n)+1\le (32/49)65^{n/10}$ for $n\ge10$. A path with a repeating ten-leaf arrangement of side branches realizes at least $65^t$ shapes with $10t+7$ leaves. [Paper (PDF)](paper/subtree_growth.pdf) · [LaTeX source](paper/subtree_growth.tex) · [Original problem](https://doi.org/10.1016/j.ejc.2024.104076)

## How many leaves does a distinct shape use?

Let $M(n,k)$ count the largest possible number of distinct shapes in a single
$k$-leaf deck of an $n$-leaf host. The exponential rate of $M(n,k)$ exists
whenever $k/n$ tends to a fixed fraction. It reaches $65^{1/10}$ at exactly
one fraction, $212/325$. The paper gives the rate throughout a neighborhood
of that fraction, including the polynomial factor. The largest single deck
has order $65^{n/10}/\sqrt n$, and every maximizing sample size lies within
$O(\sqrt n)$ leaves of $212n/325$. The
unrestricted upper proof uses strict inequalities in the finite certificate.

When $d=o(\sqrt n)$ leaves are omitted, there is an independent hand proof
of the asymptotic equivalence

$$
M(n,n-d)\sim\frac{(2n/3)^d}{d!}.
$$

The proof groups interchangeable leaves on every host. On a matching family
of hosts, the three words $LC,C,LL$ distinguish retaining a pair of side
branches from its two possible one-leaf deletions. Lean proves both finite
bounds for all host sizes and deletion counts in the theorem's range and
proves the asymptotic equivalence for every integer sequence with $d^2/n\to0$. [Paper, Sections 6–8](paper/subtree_growth.pdf) · [Finite deletion bounds](Growth/Deletions.lean) · [Asymptotic equivalence](Growth/DeletionLimit.lean) · [Fixed-size decks and block polynomial](Growth/SampleSize.lean)

## Which hosts attain the rate?

Contracting one occurrence of the four side branches $L,C,L,G$ removes ten
leaves and preserves its continuation. A sequence of hosts attains the
optimal exponential rate exactly when disjoint occurrences can be contracted
until only $o(n)$ leaves remain. For hosts that actually maximize the total
number of shapes, the number remaining is bounded independently of $n$.

For each residue $j$ modulo ten the ratio $S(10t+j)/65^t$ converges to a
positive constant. Attaching a single period gives the hand inequality
$S(n+10)-9\ge65(S(n)-9)$. The nine shapes are precisely those of the
six-leaf side tree. [Paper, Section 9](paper/subtree_growth.pdf) · [Residue limits in Lean](Growth/Residues.lean) · [Strict certificate checks](Growth/Strict.lean)

## Formal statement

`LeafGrowth.growth_order` proves the two-sided Θ estimate directly. The Comparator statements of record are `LeafGrowth.exact_growth` and `LeafGrowth.sparse_deletion_bounds`. The Challenge defines binary hosts, their leaf counts, a canonical code for unordered shapes, and the set of restricted shapes. At a fork, a nonempty sample falls entirely on one side or meets both sides. This gives the three sets in `merge`. Sorting the two child codes before pairing them identifies exchanges of siblings. The supremum in `extremal` expresses the finite maximum for each positive leaf count. [Challenge](Challenge.lean) · [Solution](Solution.lean)

| Proof step | Lean source |
| --- | --- |
| In a block with side branches of sizes 1, 2, 1 and 6, select 65 prefix-free words. Decode their concatenations from the induced shape. | [Lower construction](Growth/Lower.lean) |
| Bound the effect of attaching an arbitrary small side branch on every weighted count. | [Attachment and split inequalities](Growth/Weights.lean) |
| Check the 24 weight rows and the complete list of 94 small profiles, including every allowed transition. | [Data](Growth/Data.lean) · [Completeness](Growth/Small.lean) · [Transitions](Growth/Transitions.lean) |
| Use a small profile as the continuing branch whenever its 24 inequalities hold. Check the remaining 26 profiles in pairs. | [Partition](Growth/BasePartition.lean) · [Finite base](Growth/BaseCases.lean) |
| Induct on the host and take real nth roots of the finite estimates. | [Upper induction](Growth/Upper.lean) · [Limit](Growth/Limit.lean) |

## Scope of the catalogue result

Question clifton2025.3 concerns the total number of distinct shapes over all sample sizes. Question clifton2025.4, the source's Problem 5.3, asks for exact maxima and all maximizers of a single deck at every eligible finite pair of sizes. This draft provides asymptotics in specified sampling regimes for clifton2025.4. The further questions posed in the draft ask for the remaining fixed-fraction rate curve, the leading single-deck constants, the ten numerical residue constants, and the full classification of finite cores and period placements. They remain open here. Question clifton2025.1 concerns reconstruction from decks. Questions clifton2023.1 and clifton2023.2 concern minimum universal hosts. None of those three follows from the total growth order. [Clifton et al., Section 5](https://arxiv.org/pdf/2311.02255) · [Further questions in the draft](paper/subtree_growth.pdf)

## Why the ten-leaf period works

Section 3.1 of the paper proves by hand that the period is optimal among all
spines whose side branches are a leaf, a cherry, or the specified six-leaf
tree. Between six-leaf branches, a run of leaves and cherries gives an integer
product. The best product explains the four intervening leaves in the period.
Lean checks the gap arithmetic, the associated word count, and its application
to tree shapes. The unrestricted upper bound uses the finite certificate.
[Hand argument (PDF)](paper/subtree_growth.pdf) · [Lean proof](Growth/Spine.lean) · [Interactive diagram (download and open in a browser)](paper/phylogenetic-growth.html)

## Extensions

[The residue constants](residue-constants/README.md) take up the ten constants of S(10t + j)/65ᵗ that this paper leaves open, with an explicit lower bound for each residue class.

## Reproduce

From this directory, with the toolchain specified in `lean-toolchain` available through Elan, run

```sh
lake exe cache get Mathlib.Tactic Mathlib.Analysis.SpecialFunctions.Pow.Continuity Mathlib.Data.Nat.Pairing Mathlib.Data.Finset.Prod
lake build
lake env lake comparator --config comparator.json
python3 paper/verify_exact_growth.py
```

The Challenge has two deliberate statement holes for Comparator. The Solution proves both statements. The finite certificates use Lean kernel reduction. The standalone Python checker takes a different route, enumerating the 4,372 unordered base trees directly and testing 104,928 integer inequalities. The paper and either verification can be read independently.

To rebuild the PDF, run `pdflatex subtree_growth.tex` twice in `paper/`.

## Palomar and authorship

The selected project is `clifton2025.3-leaf-induced-growth` and the repository-relative Comparator configuration is `clifton2025.3-leaf-induced-growth/comparator.json`. The configuration selects the growth theorem and the finite deletion theorem and enables NanoDa. The root license is Apache-2.0. The-Anh Vu-Le (`vltanh`) is the responsible maintainer. OpenAI Codex developed the argument and certificate and wrote the manuscript and Lean implementation under the maintainer's direction. [Formalization metadata](formalization.yaml) · [License](../../docs/LICENSE) · [Palomar submission requirements](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)

The December 1, 2026 integration replay builds the explicit `Growth` library as well as all default targets. A new [library entry point](Growth.lean) imports all 28 existing modules. The two original Comparator targets pass their axiom audits, NanoDa and Lean; the [enforcing whole-library audit](scripts/Audit.lean) checks 1,326 declarations using only standard axioms. Existing mathematical sources, target interfaces and dependency pins are unchanged. [Executed evidence](checks/kernel-verification.json).
