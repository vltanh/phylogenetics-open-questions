# Exact decision and chromatic-number recovery for duplication–loss SuperGeneTree

Catalogue question `lafond2016.1`. This decision and recovery result uses the graph-coloring construction from PR #238 for `lafond2016.2`.

## Abstract

We use the earlier graph-coloring construction for duplication–loss SuperGeneTree from repository PR #238 to answer the 2016 complexity question. We isolate its exact decision threshold and show that the optimum encodes the chromatic number, and that the construction's coloring extractor returns an optimal coloring from every optimal supergene tree. The decision problem is NP-complete even for compatible rooted-triplet inputs and a bijection between sampled genes and species. The new finite corollaries use the prior concrete tree development, without replacing its hypotheses by axioms.

## 1. Problem and provenance

Given a rooted binary species tree and compatible rooted gene trees on possibly overlapping subsets of a gene family, seek a rooted binary tree displaying every input and minimizing the ordinary unit duplication-plus-loss cost under LCA reconciliation. The 2015 paper of Lafond, Ouangraoua and El-Mabrouk proves hardness for duplication-only cost. Lafond, Chauve, El-Mabrouk and Ouangraoua (2016 preprint, 2018 journal version) ask for the complexity of the full cost. The repository's earlier draft for question lafond2016.2, PR #238, gives a graph-coloring construction for DL inapproximability. We use the same construction and its finite bounds. Delabre et al. (2020) also use stretched species branches in a hardness proof for a segmental objective that includes full and partial losses.

For species LCAs $p,q$ of the two children of an internal gene node, let $a$ be their species LCA. The sum of edge distances to $a$ is $d(p,a)+d(q,a)$. The node's local cost is this sum minus two when $a$ differs from both $p$ and $q$, and this sum plus one otherwise. In the three cases this equals Lafond et al.'s Lemma 1, whose internal-vertex counts exclude the endpoints of a nontrivial path.

## 2. Concrete construction and reused bounds

Let H be a nonempty finite simple graph with m vertices. For every vertex v use two distinct genes v0,v1 in two different species-tree root branches. The old species tree S0 has height h, chosen balanced so h ≤ 1+ceil(log2 m). Each graph edge vw requires the four rooted triples v0 v1 | w0, v0 v1 | w1, w0 w1 | v0, w0 w1 | v1.

Stretch both species-tree root edges by K ≥ 1 inserted branching vertices, each with a side-leaf dummy species; place exactly one gene in every added species. Anchor triples force a root split between the old and dummy genes. Require also the binary dummy tree induced by the stretched species tree. Thus every species is represented, with one gene per species. The dummy tree can equivalently be supplied by all of its determining rooted triples. For the anchor constraints, choose one old gene $a_0$ and one dummy gene $z_0$. Each other old gene $a$ must satisfy $a_0a\mid z_0$, and each other dummy gene $z$ must satisfy $z_0z\mid a_0$. At the LCA of the two anchors, the first family places the old genes on the side of $a_0$ and the second places the dummies on the side of $z_0$. Their LCA therefore contains every leaf and is the root.

Let B=(2m−1)(2h+1). For an old tree T each local DL cost is at most 2h+1, giving total cost at most B. Write p0(T), p1(T) for the counts of its maximal clades contained in each of the two old species-root branches. The exact full cost is

    C(T) = 3 + DL_S0(T) + K(p0(T)+p1(T)).

Indeed, each stretched branch contributes K losses for every lineage entering its old side; the dummy tree contributes two losses and the top joining vertex one duplication. PR #238 develops these identities and normalizes arbitrary feasible candidates. The repaired copy of its library in this package proves those results and the following bounds:

- **Extraction bound:** Every feasible full candidate U yields a proper coloring with j colors and 2Kj+3 ≤ C(U). Each side's maximal pure clades partition the old genes of that side. Adjacent vertices cannot lie in one such clade because the four triples require separate paired clades. Select the smaller side's partition; then 2j ≤ p0+p1.
- **Upper witness:** Every proper k-coloring yields a feasible U with C(U) ≤ 2Kk+B+3. Assemble one pure-left and one pure-right subtree per nonempty color class, join them, then join the class trees in a binary skeleton and attach the dummy tree. The old tree displays all edge triples and has at most 2k pure frontier clades.

The finite results below apply to the actual FullFeasible predicate and dlCost definition of MinSGTGap, including their stronger generic binary-address-map scope. We use the two prior bounds as proved lemmas, not assumptions about arbitrary cost functions.

## 3. Exact results

**Theorem 1 (decision equivalence).** Assume B<2K. For every natural k, H is k-colorable if and only if a feasible full gene tree has C(U) ≤ 2Kk+B+3.

Proof. The forward implication is the upper witness. For the reverse implication, the extraction bound supplies a j-coloring. If j>k, then j≥k+1 and nonnegative multiplication gives 2K(k+1)≤2Kj. Consequently C(U)≥2K(k+1)+3>2Kk+B+3, a contradiction. Thus j≤k; the canonical inclusion of j colors into k colors extends the proper coloring. ∎

**Theorem 2 (optimal-cost window).** Under the same hypotheses, let χ be the smallest number of colors of H and let U* be any optimum feasible tree. Then

    2Kχ+3 ≤ C(U*) < 2K(χ+1)+3.

Proof. Every extracted coloring uses at least χ colors, so the prior chromatic lower bound gives the first inequality. A χ-coloring supplies a witness W of cost at most 2Kχ+B+3. Optimality gives C(U*)≤C(W). Because B<2K the strict upper inequality follows. ∎

In particular, χ = floor((C(U*)−3)/(2K)). This displayed floor formula is exactly the integer-interval interpretation of Theorem 2; no floating-point calculation is required.

**Theorem 3 (optimal extraction).** Under Theorem 2's assumptions, the extraction algorithm returns a proper coloring with j=χ, still satisfying 2Kj+3≤C(U*).

Proof. Apply the extraction bound and Theorem 2. Minimality of χ gives χ≤j. If j≥χ+1 then 2Kj+3≥2K(χ+1)+3>C(U*), contradicting the extraction bound. Therefore j≤χ and equality holds. ∎

## 4. Complexity

Choose K=B+1, a positive integer with B<2K. Construct the species tree and constraints as in Section 2; a graph-coloring witness always exists using m colors, so the constructed input trees are mutually compatible. Set the integer decision budget to 2Kk+B+3. All construction sizes are polynomial in the graph encoding; indeed the balanced tree has h=O(log m), hence the number of genes is 2m+2K=O(m log m), and the determining triples of the dummy tree number O(K^3). Theorem 1 gives a many-one reduction from graph k-colorability, already NP-complete at k=3. Membership in NP follows by certifying a rooted binary tree on the given genes: check leaf coverage, compute each input restriction and compare topology, compute LCA mapping and sum local duplication/loss costs, all in polynomial time. Consequently the ordinary unit-cost DL SuperGeneTree decision problem is NP-complete even with compatible rooted-triplet inputs and complete one-gene-per-species sampling. The optimization problem is NP-hard. The feasible set is nonempty and finite up to child swaps, so an optimizer exists. Every optimizer yields an optimal coloring by Theorem 3. PR #238 develops the stronger approximation consequence of the same construction.

## 5. Formal fidelity and status

| Statement | Lean target |
| --- | --- |
| Theorem 1 | MinSGTDecision.exact_budget_iff |
| Theorem 2 | MinSGTDecision.optimal_window |
| Theorem 3 | MinSGTDecision.exact_extraction |

The three statements match the Challenge and Solution. Lean uses `n+1` for $K$ and `baseBound (Fintype.card V) h` for $B$. The exact theorems call the inherited constructive bounds with the same concrete tree and cost definitions. The pinned build and axiom audit passed the dependency and the three exact theorems. Default-kernel Comparator accepted the three Palomar targets. The [dependency manifest](../lean/DEPENDENCY.tsv) records the original blobs and the pinned-build repairs.

The finite formalization verifies the decision equivalence, the interval, and the existence of an optimal coloring from an optimal tree. The identification of the source reconciliation cost, the polynomial-time reduction, NP verification, and rooted-triplet determination are justified in the manuscript or its references.

## References

1. Lafond, Ouangraoua and El-Mabrouk. Reconstructing a SuperGeneTree minimizing reconciliation. BMC Bioinformatics 16, S4 (2015). https://doi.org/10.1186/1471-2105-16-S14-S4.
2. Lafond, Chauve, El-Mabrouk and Ouangraoua. Gene Tree Construction and Correction using SuperTree and Reconciliation. arXiv:1610.05068 (2016); IEEE/ACM TCBB 15 (2018), 1560–1570. https://doi.org/10.1109/TCBB.2017.2720581.
3. Vu-Le. Almost-linear inapproximability of duplication–loss supergene trees. Research draft, 29 Nov 2026, https://github.com/vltanh/phylogenetics-open-questions/pull/238 (primary dependent proof).
4. Delabre et al. Evolution through segmental duplications and losses: a Super-Reconciliation approach. Algorithms for Molecular Biology 15 (2020), 12. https://doi.org/10.1186/s13015-020-00171-4.
5. Garey and Johnson. Computers and Intractability (1979), graph 3-colorability.
