# Which required rooted triples survive in the canonical LCA network?

**Claimed** for `ebert2026-triples.3`. Given a required rooted triple `xy|z`, compute the smallest set containing `x,y` closed under the two leaf implications of every required triple. The canonical DAG displays `xy|z` exactly when this set excludes `z`. This also works for sparse inputs and inputs whose seed relation is nonrealizable. The paper gives a dense thin family on every number of leaves from four onward on which zero required triples survive. With forbidden triples one adds the activated leaf implications before running the membership test.

- [Paper (PDF)](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Leaf algorithm and sharp family](checks/canonical.py) and [comparison against the canonical quotient](checks/check.py)
- [Lean definitions](lean/CanonicalSN/Defs.lean), [theorem targets](lean/CanonicalSN/Main.lean), and [standalone Palomar source archive](CanonicalSN-source.tar.gz)

## Formulation and literature

The original question concerns the canonical DAG of a nonrealizable relation in the ancestor-based model, irrespective of whether some other DAG would do better. Theorem 3.7(X2) distinguishes raw strict requirements from ties introduced by closure; the zero construction violates that exact condition. Definitions 3.4, 3.5 and 5.7 specify the canonical quotient and the forbidden-pair extension. The paper handles both the extended and unextended DAG. [Ebert, Lindeberg and Hellmuth, §7, p. 28](https://arxiv.org/abs/2606.24415v1)

Jansson and Sung introduced the SN-set used in the membership test. Their Lemma 7 computes a single pair closure even without density. In the dense case Jansson, Nguyen and Sung's SN-tree gives all pair closures in cubic time. The new step is to identify this leaf operator with the columns of the canonical LCA relation and use it to answer the survival and worst-case questions. [Jansson and Sung, p. 65](https://doi.org/10.1016/j.tcs.2006.06.022) · [Jansson, Nguyen and Sung, Lemma 3.5 and Theorem 3.1](https://df.lth.se/~jj/Publications/triplets_to_gn4_SODA2005.pdf)

The historical package maps, catalogue v2 records and open/closed PRs were checked on December 1, 2026. The related saturation manuscript proves that different schedules give the same final relation. Here the leaf computation determines exactly what that relation displays. [Related PR 683](https://github.com/vltanh/phylogenetics-open-questions/pull/683)

## Source bridge and checks

| Paper | Source model in the Lean draft |
| --- | --- |
| Lemma 1 | `Covers` and `cl` encode the primary source's intersection. `leafClosure` is intersection over leaf sets obeying the seed implications. `comparison_iff_inside` relates these objects. |
| Theorem 2 | `IsPairLCA` tests a least common upper bound in the quotient preorder; two representatives coincide in the quotient exactly when comparable in both directions. `Displays` uses that order. `survivor_iff` tests the actual required triple using `SN`. |
| Theorem 3 | `DenseThin` selects one representative on each unordered leaf three-set. `FailsX2` uses positive-length paths in the raw seed. `dense_zero` quantifies over every `n ≥ 4`. |
| Corollary 4 | `Final` uses the relation algorithm. `leafFinal` uses a second run on activated leaf implications. `afterExtension` records the effect of the source's Observation 2.5. `forbidden_survivors` relates the outputs. |

Run `python checks/check.py` from this directory. All 64 three-leaf input pairs and 250 seeded four- and five-leaf comparisons passed. The reference recomputes transitive and cross-consistent closure, forms the quotient classes, and searches explicitly for least common upper bounds. The dense thin examples were checked on four through twelve leaves, and the literal quotient check was also run on the examples up to six leaves. Tectonic built the three-page PDF. The four Lean target proofs remain unfinished. The four Challenge placeholders are deliberate. Lean, axiom auditing and Comparator were deferred.

OpenAI Codex developed the proof, manuscript, software and draft formalization using the Formal Phylogenetics catalogue. Human review is pending.
