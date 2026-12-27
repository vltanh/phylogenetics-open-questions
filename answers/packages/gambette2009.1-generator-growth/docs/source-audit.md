# Source and novelty audit

Audit date: 29 November 2026. Question: `gambette2009.1`, §2.3 of *The Structure
of Level-k Phylogenetic Networks*. This audit supports a research draft and does
not certify priority or exhaustiveness of the literature search.

## Original problem and conventions

- Gambette, Berry, Paul (2009), [author PDF](https://igm.univ-mlv.fr/~gambette/2009GambetteBerryPaulGenerators.pdf),
  [DOI](https://doi.org/10.1007/978-3-642-02441-2_26). The author PDF was indexed
  with the definition and bounds; direct fetching intermittently timed out.
  Definition 2.1 was also retrieved from an indexed full-text mirror and checked
  independently by another research agent. §2.3 gives
  `2^(k−1) ≤ g_k < (k!)²50^k` and asks for tighter bounds.
- The model is a finite directed acyclic **multigraph** with root `(0,2)`, tree
  nodes `(1,2)`, hybrids `(2,0)` or `(2,1)`, and ordinary leaves `(1,0)`.
  Generators are biconnected strict level-`k` instances. Parallel arcs are
  permitted and isomorphism forgets all vertex labels.
- The draft retains the original ordinary-leaf clause and proves that
  biconnectivity rules it out. It admits the two-vertex double-arc generator and
  does not impose binary-network restrictions from later leaf-only models.
- The [author's generator software page](https://monge.univ-mlv.fr/~gambette/ProgGenerators.php)
  reports the small counts `1,4,65,1993,91454` for levels one through five.
  Our separate exhaustive source-model check recovers the first two.

## Related counting results checked

| Primary source | Scope seen in the source | Relation to this draft |
| --- | --- | --- |
| McDiarmid, Semple, Welsh (2015), *Counting phylogenetic networks*, [author PDF](https://www.math.canterbury.ac.nz/~c.semple/papers/MSW13.pdf), [DOI](https://doi.org/10.1007/s00026-015-0260-2) | Full primary PDF retrieved. Theorem 1.1 gives all-vertex-labelled general-network growth `n^(3n/2+O(n/log n))`. §1 requires sinks of indegree one and excludes parallel arcs. | Important counting-method precedent. Its stated theorem does not directly count unlabelled leafless biconnected generators by reticulation number. A further translation is required; no claim that one is impossible. |
| Billey, Konvalinka, Matsen (2017), *On the enumeration of tanglegrams and tangled chains*, [arXiv](https://arxiv.org/abs/1507.04976), [author PDF](https://users.fmf.uni-lj.si/konvalinka/tanglegrams.pdf) | Exact and asymptotic counts for pairs of rooted binary trees matched at their leaves. | The lower construction is a restricted two-caterpillar tanglegram construction. Its symmetry quotient is established tanglegram methodology, not a new combinatorial object. Existing tanglegram results already support factorial counting scales after suitable graph-model translation. We provide the explicit generator bridge and finite `k!/8` bound independently. |
| Bouvel, Gambette, Mansouri (2020), *Counting phylogenetic networks of level 1 and 2*, [arXiv](https://arxiv.org/abs/1909.10460), [DOI](https://doi.org/10.1007/s00285-020-01543-5) | Exact and asymptotic enumeration with growing leaf number at levels one and two. The primary abstract and author publication records were checked. | Fixed low levels, rather than a growing generator level. No growing-`k` generator claim was located in the material reviewed. |
| Stufler (2022), *A branching process approach to level-k phylogenetic networks*, [primary full text](https://onlinelibrary.wiley.com/doi/full/10.1002/rsa.21065), [arXiv](https://arxiv.org/abs/2102.10329) | Full primary text retrieved. Level `k` is fixed, leaves grow; generators appear as a finite family in §3. | This does not state the present estimate as `k` grows. |
| Gunawan, Rathin, Zhang (2020), *Counting and enumerating galled networks*, [primary preprint full text](https://arxiv.org/html/1812.08569v1), [journal](https://www.sciencedirect.com/science/article/pii/S0166218X20300974) | Full primary preprint retrieved. One-component (1-galled) networks are counted by a recurrence through twin-cherry-free dup-trees, with labelled leaves and all reticulation children leaves. | The construction is closely related. One tree component does not impose biconnectivity of the leaf-deleted graph; leaf-labelled counts are also a different quotient. No generator bound or asymptotic was stated in the text reviewed. |
| Fuchs, Yu, Zhang (2022), *Asymptotic enumeration and distributional properties of galled networks*, [primary author PDF](https://web.math.nccu.edu.tw/mfuchs/enum-galled-networks-rev.pdf), JCTA 189, 105599 | Full primary PDF retrieved. Proposition 1 gives a precise first-order asymptotic for leaf-labelled one-component galled networks with `n` leaves. Corollary 1 makes `n` minus their reticulation count asymptotically Poisson. The text contains no generator or biconnectivity statement. | These strong later results are relevant to a possible alternative lower bound after an additional blob/label-quotient analysis. They must not be dismissed as unrelated. They do not themselves state the exact unlabelled one-blob generator sandwich used here. |

Additional search leads included fixed-reticulation normal/hybridization
enumeration, 2026 spinal-network enumeration, and the 2025/2026 caterpillar
tanglegram reconstruction paper [arXiv:2501.13670](https://arxiv.org/abs/2501.13670).
The last concerns reconstruction from deleted matched pairs. Those leads were
screened by primary titles/abstracts, not audited in full for every implicit
enumerative consequence.

## Search coverage and conclusion

Searches included combinations of “level-k generator”, “number of generators”,
“factorial”, “asymptotic”, “k log k”, “leafless binary DAG”, “unlabelled network”,
“one-component galled network”, and “caterpillar tanglegram”. The source author's
enumeration page and later work in leaf-labelled network enumeration were checked.

No explicit published statement of `k! ≤ 8g_k ≤ 8(256k)^k`, or of the resulting
`log g_k = k log k + O(k)` **for the exact 2009 generator model**, was located in
this focused search. This is a report of search results, not evidence of absence.
Existing tanglegram enumeration, bounded-degree graph counting, or the later
one-component galled results may already yield aspects of the logarithmic scale
through further arguments. The manuscript therefore credits those precedents,
does not claim a first proof, and leaves specialist novelty review outstanding.

## Scope decision

Keep the catalogue question **partial**. The finite sandwich closes the leading
logarithmic gap, while an exponential constant, asymptotic equivalent and exact
enumeration remain unaddressed. The deliverable is a manually audited Lean draft;
neither Lean's kernel nor Comparator has run. The standard Stirling consequence
is stated as an unnumbered deduction and is not included in the formal target list.
