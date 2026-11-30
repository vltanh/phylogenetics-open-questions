# Lasso branching is exactly clique-minor order

**Result status: Partial.** The draft characterizes realizable root degrees from the cord graph through clique minors. It does not characterize every lasso for a specified or unknown rooted tree.

This label records coverage of the catalogue question. The Lean source is reviewed and uncompiled; kernel acceptance, external expert review and Palomar submission remain pending.

**Question:** `huber2013.1` (Huber–Popescu, 2013): understand rooted-tree lassos directly from the cord graph, without the unknown tree's child-edge graphs.

**Result.** For every connected graph `G` of available taxon pairs and every `k ≥ 2`, the graph supports a topologically lassoed rooted tree with root degree exactly `k` if and only if `G` has a `K_k` minor. The largest possible degree is therefore the Hadwiger number, and every degree from 2 up to that maximum occurs. Any branching supported in a taxon subset can be realized at the root on the entire connected taxon set. The same conclusions hold for strong lassos in the proper equidistant setting.

The result characterizes one substantial invariant of all supported trees. The broad catalogue question remains **partial**; it does not recover a prescribed unknown tree or resolve arbitrary numerical partial-distance completion.

[Draft paper](docs/paper.pdf) · [LaTeX](docs/paper.tex) · [Proof library](lean/LassoMinors/Main.lean) · [Independent Challenge](lean/palomar/LassoMinors/Challenge.lean)

## Why the result holds

The published Huber–Popescu child-edge criterion says that a rooted tree is topologically lassoed exactly when each pair of children at every internal vertex has an observed cord between its leaf sets. It also implies the strong-lasso condition.

1. Every descendant leaf cluster in such a tree induces a connected cord graph. Thus the root's child clusters are disjoint, connected, mutually adjacent branch sets for a complete minor.
2. In a connected graph, any clique-minor model can absorb unused vertices, one adjacent vertex at a time, until its branch sets partition all taxa.
3. Each connected branch set supports an explicit binary tree: grow a connected ordering, adjoining the next taxon as the second child of a new binary root. Attach these trees to one root.

The construction converts an arbitrary complete-minor certificate to a literal leaf-labelled phylogenetic tree of the prescribed root degree. It places no fixed bound on taxon count or root degree.

## Consequences and prior work

The decision problem is NP-complete when `k` is part of the input, by the identity reduction to Eppstein's connected clique-minor instances. Maximum root degree cannot be computed in `n^{o(n)}` time under ETH, by the published Hadwiger-number lower bound and connected-component decomposition. An `n^{O(n)}` partition-enumeration algorithm matches this exponent scale. Fixed `k` remains tractable by fixed-minor algorithms.

These are transfers of published graph-minor theorems, not claims to have newly proved their hardness results. The local lasso criterion and cluster-connectivity lemma are also explicitly credited. The novel claim is the exact root-degree/minor equivalence, its constructive conversions, and the resulting interpretation for unknown-tree lassos. The source audit found no such characterization in the original or the 2015 follow-up; bibliographic priority still requires independent review.

- [Huber–Popescu, 2013](https://doi.org/10.1007/s11538-013-9815-8): Theorems 6.1 and 7.1; original question in Section 9.
- [Huber–Kettleborough, 2015](https://doi.org/10.1137/130927644): Proposition 3.3 gives cluster connectivity; later results describe distinguished minimal lassos through block graphs.
- [Eppstein, 2009](https://doi.org/10.7155/jgaa.00183): NP-completeness of clique-minor order; the reduction's graphs are connected.
- [Fomin et al., 2020](https://arxiv.org/abs/2004.11621): `n^{o(n)}` lower bound under ETH.

## Lean draft and exact scope

The Lean source uses actual recursive leaf-labelled trees, with disjoint child supports and at least two children per internal vertex. Connectivity is the standard finite-cut condition, and minor models are concrete finite branch sets. No predicate assumes the desired equivalence.

| Paper result | Lean declaration |
|---|---|
| Lemma 2.1: connected union | `connected_union` |
| Lemma 2.2: hierarchy exists iff connected | `tree_connected`, `extend_tree`, `tree_exists_iff_connected` |
| Lemma 3.1: complete partial branch sets | `enlargeModel`, `complete_model` |
| Theorem 1.1: prescribed root degree iff minor | `root_degree_iff_clique_model` |
| Spectrum and optimization equality | `root_spectrum_eq_minor_spectrum`, `maximum_root_degree_eq_hadwiger`, `root_spectrum_eq_interval` |
| Corollary 3.2: local branching at global root | `local_root_can_move_to_global` |
| Corollary 3.3: all lower degrees | `root_degree_downward_closed` |

The formalized class is defined using the published child-edge theorem, exactly as in the paper's combinatorial development. That theorem's original metric proof is cited, not re-formalized. The graph-minor complexity results and their complexity-class deductions are likewise external background; no Lean theorem asserts NP-completeness or ETH hardness.

The optimization theorem uses the untruncated clique-minor spectrum, including orders zero and one. The library proves every minor order is at most the taxon count, the root spectrum is nonempty for connected sets of at least two taxa, both maxima are attained, and the complete degree spectrum is the interval ending at the ordinary Hadwiger number. The constructive existence proof uses only binary joins; a separate predicate classifying binary trees is not a submitted target.

**Verification status:** complete source draft, statically audited and reviewed by a separate research agent; Lean compilation and kernel/Comparator execution were deliberately not run. There are no `sorry` or added `axiom` declarations in the proof library or Solution. Eight intentional `sorry` statements occur in the independent Challenge. The package is prepared for Palomar, not submitted or certified by Palomar.

## Independent computation

`python3 checks/verify.py` passed on every labelled graph through five vertices: **1,099 graphs**, including **772 connected graphs**. It independently enumerated rooted trees (236 on five labels) and partial clique-minor models, compared their complete degree spectra, checked local-to-global containment and downward closure, and replayed **41,522** branch-model-to-tree constructions. This bounded audit supplements the uniform proof.

`python3 checks/verify_package.py` checks the copied definitions, exact Challenge/Solution signatures, absence of proof holes outside the Challenge, configuration targets, and the paper-to-Lean map. It does not invoke Lean.

## Reproduction

```sh
python3 checks/verify.py
python3 checks/verify_package.py
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
cd ../lean
python3 scripts/sync_challenge_defs.py --check
```

Optional subsequent formal verification, not performed for this draft:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/LassoMinors/comparator.json
```

The Palomar project path is `huber2013.1-lasso-clique-minors/lean`. It is pinned to Lean/Mathlib `v4.37.0-rc1`; the manifest pins dependencies. The Challenge imports Mathlib and reproduces the definitions verbatim, while the Solution imports the proof library. The comparator configuration selects eight statements and permits only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex researched the connection, wrote the argument, Lean source, checker, and manuscript, and performed the source and finite audits. A separate agent reviewed the mathematics, primary sources, and draft proof. No independent human review is claimed. Apache-2.0, as in the repository's [LICENSE](../../docs/LICENSE).
