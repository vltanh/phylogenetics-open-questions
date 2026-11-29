# Source audit, scope, and attempts

Audit date: 29 November 2026. Catalogue identifier: **tazehkand2012.4**.

## Primary sources

1. Soheil Jahangiri Tazehkand, Seyed Naser Hashemi, and Hadi Poormohammadi, *New heuristics on rooted triplet consistency*, [arXiv:1205.3532](https://arxiv.org/abs/1205.3532), first posted in 2012 and revised in 2013. The catalogue's approximation question is Section 5, item 4; the primary [PDF](https://arxiv.org/pdf/1205.3532) was inspected.
2. The same authors, *New heuristics for rooted triplet consistency*, **Algorithms 6(3)** (2013), 396–406, [doi:10.3390/a6030396](https://doi.org/10.3390/a6030396), [publisher full text](https://www.mdpi.com/1999-4893/6/3/396). Algorithm 1 on journal page 400 is the operative specification. Section 5, item 4 repeats the general/reflective approximation question. The paper is CC BY 3.0; this package paraphrases its definitions and algorithm and credits the authors.

## Model checks

The input is an arbitrary set of rooted triplets; it need not be dense or reflective. A rooted phylogenetic output tree is binary. The algorithm increments the close pair by one and decrements both cross pairs by one, then sorts all pairs **once**. It does not recompute aggregate similarities after a merge. A pair joins its two current components if they differ, otherwise it is skipped. These details were independently checked by the parent and alignment research agents against the primary source.

The source already gives reflective correctness intuition for its **unrefined** closeness discussion. The draft credits that point and proves the exact refined-score formula and every-tie correctness for the implemented Algorithm 1. It does not claim to invent the basic idea that full reflective data can be reconstructed.

The new obstruction uses distinct unweighted triplets, an explicit compatible binary witness, the exact input leaf union, the source's full pair list, and every tie order. Its score is not based on an assumed dynamic agglomerative routine or a prescribed favorable/adversarial tie order. The other program named FastTree/FastTree2, by Price and collaborators, is outside scope.

## Search and novelty boundary

Primary-source searches for the authors plus FastTree approximation and for refined-closeness counterexamples recovered the original article and related triplet work; no resolution of this exact stated approximation question was identified in that screening. This is not a certified exhaustive literature or publication-priority search. No source authors were contacted.

The results are a full answer for reflective inputs and a strong negative result for general inputs. The family has loss asymptotic to `N/27`; this **does not** establish that linear loss is the worst possible for all inputs. A matching universal `O(N)` factor, or a stronger bad family, is left open. Approximation hardness for all algorithms is also outside the result.

## Screening and proof routes

The fourth batch screened older quartet/consensus approximation and graph problems before selecting this question. Above-guarantee MQI already had a catalogue-recorded parameterized result, and model-sensitive breakpoint-center results required extra directed/undirected auditing. The source's exact static score rule made FastTree the strongest direct route within this track.

The first successful construction combines cubic many reverse-caterpillar requests with quadratic many anchor boosters. The boosters give a strictly forced prefix, so no tie-order assumption is needed. The compatible witness is a second explicit caterpillar. The formal proof uses the stronger local fact that each main leaf's anchor edge strictly dominates every other incident edge; any prefix path from that leaf therefore certifies that its anchor edge has appeared.

For reflective input, counting the two negative alternatives gives the exact refined score. The draft also proves strict crossing separation through positive-outgroup set inclusion. This route avoids assuming an LCA algorithm and accommodates arbitrary equal-score orders. Finite cardinality minimality constructs the least containing cluster in Lean.

An exploratory universal linear-factor argument was not completed. No such guarantee is assumed by the paper, interface, code, or metadata. Throughput was prioritized after obtaining the two uniform results, exact counts, concrete execution model, and complete package.

## Formal and experimental status

Lean and Mathlib are pinned to `v4.37.0-rc1`. Pinned primary Mathlib source was checked for the order-isomorphism construction, order transport, relation closure API, and relevant finite sums. Proofs received agent source review, including an independent alignment-track review. They remain **uncompiled**; no axiom audit, Comparator/NanoDa run, or independent human review is claimed.

The hierarchy/graph representation and mutable union-find implementation correspondence are explained in the paper. The Lean model contains actual finite edge permutations, exactly one new edge per rank, reachability components, singleton initialization, and display equivalence. All main finite results have matching source declarations. The Python checks and CLI are external verification aids, not trusted proof axioms.
