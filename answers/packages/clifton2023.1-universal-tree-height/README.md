# clifton2023.1 · The height of a smallest universal tree shape

For rooted, unlabelled, nonplane full binary trees, let $u(n)$ be the fewest leaves in a host displaying every $n$-leaf shape as a leaf-induced restriction. Clifton and coauthors asked whether a host of this size can always have height $n-1$. Their computations established this through order 11. [Original Problem 28](https://arxiv.org/abs/2308.06580) · [Subsequent deck study, Table 4 and Appendix B](https://doi.org/10.1016/j.ejc.2024.104076)

**The answer is yes at orders 12 and 13.** The exact minima are $u(12)=28$ and $u(13)=30$. Every 28-leaf 12-universal host has height 11. At order 13 we exhibit a 30-leaf host of height 12. The question at all orders remains open.

[Manuscript](paper.pdf) · [LaTeX](paper.tex) · [28-leaf witness](witness.nwk) · [30-leaf witness](witness13.nwk)

For every positive $N$ we construct a host of the minimum possible height $N-1$. If $M$ is the greatest power of two at most $N+1$, its exact leaf count is

$$
C(N)=(M^2+2)/6+(N+1-M)M/2.
$$

Its depth-$(n-1)$ truncation is $n$-universal for every $1\le n\le N$. The lower and upper limits of $C(N)/N^2$ are $1/6$ and $3/16$. These are costs of this explicit construction. No optimum value for arbitrary $N$ follows from them.

A family of three prescribed $3a$-leaf shapes, for every $a\ge3$, demonstrates a limitation of tree compression. Its unrestricted common-host minimum is $4a$. At height $3a-1$ it is $5a-2$.

## Paper and Lean

All declarations have namespace prefix `UniversalHeight`. The formal trees have ordered constructors. The equivalence `emb_iff` identifies their display relation with membership in the [unlabelled, nonplane leaf-induced deck](../clifton2025.3-leaf-induced-growth/Growth/Deck.lean). The universal quantifier in `Universal n H` runs over every oriented representative of every rooted shape of size $n$. In the two Newick files every occurrence of `x` denotes one leaf.

| Statement in the paper | Lean declaration and formal scope |
| --- | --- |
| Theorems 1 and 3, orders 12 and 13 | [Audit](Audit.lean), `orders_twelve_thirteen`, gives the unrestricted lower bounds over all hosts, both affirmative minimum-height witnesses, and the forced height for every 28-leaf 12-universal host. |
| Positive calculations | [Witness](Witness.lean), `shapes_complete`, `num_twelve`, `num_thirteen`, `twelve_checked`, `thirteen_checked`, `twelve_witness` and `thirteen_witness`. The checked enumeration has 451 and 983 representatives in the respective layers. Each of the 1,434 display checks is kernel-evaluated, and the completeness proof transfers them to arbitrary trees. |
| Negative calculations at 12 | [ObstructionLower](ObstructionLower.lean), `nineteen_obstruction_lower` for any host containing nineteen specific targets, `eight_obstruction_lower` for seven twelve-tip patterns plus a thirteen-tip caterpillar, and `universal_twelve_lower`, `universal_twelve_min_height` for the original universal property. The second calculation implies the larger 21-demand obstruction used in the paper. |
| Theorem 2 | [ObstructionWitnesses](ObstructionWitnesses.lean), `Obstruction.deletion_witnesses`. For each of the nineteen individual deletions, an actual host has at most 27 leaves and displays every remaining demand. The module checks all 342 display relations. No claim about smallest possible obstruction cardinality is needed. |
| Negative calculation at 13 | [ThirteenLower](ThirteenLower.lean), `fifteen_obstruction_lower` for any host displaying the fifteen reported thirteen-tip targets, `universal_thirteen_lower` and `order_thirteen`. [ProfileSoundness](ProfileSoundness.lean) proves the finite certificate correct by induction on actual hosts. |
| A general tree may lose universality when clipped | [Witness](Witness.lean), `arbitrary_clip_fails`, gives a 4-universal tree whose depth-3 clipping loses the balanced four-leaf tree. [UniversalHeight](UniversalHeight.lean), `cat_display`, gives the exact equivalence between displaying a caterpillar and meeting the corresponding height threshold. |
| Theorem 4, universality and depth | [AllNSpine](AllNSpine.lean), `AllN.in_tail`, `AllN.host_universal`, `AllN.host_height`. For every target $S$, every spine-tail offset $p$, and $p+\lvert S\rvert\le N$, it displays $S$ within $\lvert S\rvert-1$ levels. At $p=0$ this is the stated truncation property. |
| Theorem 4, exact width and rates | [AllNSize](AllNSize.lean), `AllN.count_step`, `AllN.exact_count`, `AllN.envelopes`, `AllN.height_optimal_construction`, and [AllNLimits](AllNLimits.lean), `AllN.ratio_liminf`, `AllN.ratio_limsup`. All sizes belong to the actual recursively constructed tree. In `exact_count` the formal band parameter is one less than $h=\lfloor\log_2(N+1)\rfloor$, and both endpoints are allowed. |
| Theorem 5 | [PartialDeckGap](PartialDeckGap.lean), `PartialDeck.sharp_gap`, proves both matching minima for the three specified shapes. The Lean parameter is $k=a-1$, with $k\ge2$. |

The dyadic specializations and the preliminary depth-controlled spine construction are also checked in [DyadicSpine](DyadicSpine.lean), [SpineSize](SpineSize.lean), and [TightSpineSize](TightSpineSize.lean).

## Reproduce

Use Lean 4.35.0 as pinned by `lean-toolchain`. The Lake package imports the sibling [clifton2025.3-leaf-induced-growth](../clifton2025.3-leaf-induced-growth) project. From this directory run

```sh
lake build
python3 verify.py
c++ -std=c++17 -O3 -Wall -Wextra enumerate.cpp -o /tmp/universal-tree-height-enumerate
/tmp/universal-tree-height-enumerate lower
/tmp/universal-tree-height-enumerate height
```

[verify.py](verify.py) uses Python's standard library. It verifies both Newick witnesses, builds inclusion-maximal profiles independently of the Lean certificates, and excludes leaf budgets 27, 28, and 29 for the three respective obstructions. The closures contain 59, 61, and 52 patterns, and the final frontier sizes are 19, 8, and 16.

[enumerate.cpp](enumerate.cpp) enumerates actual unordered host shapes. Its `lower` mode finds zero 12-universal hosts on 27 leaves. Its `height` mode finds 535 hosts on 28 leaves at height at most 11 and tests all remaining 29-leaf root decompositions at order 13. The proven forced height makes 535 the total number of minimizing hosts at order 12. The multiplicity 535 and the full-profile frontier widths are external counts. Lean verifies the two target counts, both optimal sizes, the height claims and the finite obstructions. The unrestricted C++ run used about 5.6 GiB of memory, and the height-restricted run used about 1.3 GiB.

The compressed Lean tables need upper profiles for small daughters only. At larger budgets they certify smaller forbidden masks forced into the other daughter. Each induction hypothesis quantifies over actual hosts. The concrete table checks use `decide +kernel`. [Audit](Audit.lean) prints the proof axioms for the principal statements.
