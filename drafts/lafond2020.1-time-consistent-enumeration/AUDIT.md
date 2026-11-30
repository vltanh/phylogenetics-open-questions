# Model, proof and source audit

## Primary sources and credited contracts

Lafond and Hellmuth (2020), [publisher full text](https://link.springer.com/article/10.1186/s13015-020-00175-0), supplies:

- The event-labelled gene-tree model and observability conditions O1–O3.
- The informative rooted triples and auxiliary graph A(T,S), including all A1–A4 edge types.
- Theorem 2: a time-consistent reconciliation exists exactly when the species tree displays the informative triples and the auxiliary graph is acyclic.
- Lemma 1: every refinement of a time-consistent species tree is time-consistent.
- Theorem 6: the cubic-time GTC decision/construction algorithm.

Classical rooted-triple representation and BUILD are background. The original source is Aho, Sagiv, Szymanski and Ullman (1981), [DOI 10.1137/0210030](https://doi.org/10.1137/0210030). Complete compatible rooted-triple codes identify binary trees; a rooted tree's complete triple set determines its topology. The new work does not claim to reprove the published GTC or BUILD algorithms in Lean.

Hernández-Rosales et al. (2012), Theorem 9, realize a prescribed triple set using speciation gadgets and a duplication root in their model without transfer. Ng and Wormald (1996) give an enumeration algorithm for display constraints. The new conditioning calculation tracks the existing gene tree's timing graph, including transfer arcs. [Triple realization](https://doi.org/10.1186/1471-2105-13-S19-S6) · [Rooted subtree enumeration](https://doi.org/10.1016/0166-218X(95)00074-2)

The paper states these contracts before using them. The new conditioning lemma is proved from explicit event-graph fields; it is not assumed as an extension-oracle hypothesis.

## New arguments reviewed

1. **Actual gadget.** Six new vertices comprise one duplication parent, two speciation vertices and three gene leaves. Old children, transfer edges and vertical descendant species sets are preserved. New labels are among the existing taxa; the three gadget taxa are distinct. The operation preserves the source observability conditions.
2. **Informative triples.** The attachment adds exactly the unordered rooted triple ab|c. A duplication root contributes no speciation triple; no transfer edge is added.
3. **Auxiliary graph.** The only non-isolated additions are four strict species-ancestry shortcuts and three outgoing arcs from the fresh duplication source. Both its A1 arcs and its A3 arc are counted. Explicit graph-copy arguments connect the reduced graph to the actual full vertex universe.
4. **Positive conditioning.** LCA identities and maximal, distinct taxon leaves establish all four strict paths when ab|c is displayed. Attaching the gadget therefore preserves the old consistency condition and adds precisely that display requirement. Repeated attachments condition on any finite set of required triples.
5. **Complete prefix search.** Each three-taxon set has three possible rooted resolutions. A prefix is retained exactly when its attached instance has a completion. The formal finite-word search proves correctness, disjoint first-symbol branches and productivity of every retained node. Complete binary-tree codes use the cited rooted-triple correspondence.
6. **Canonical ownership.** Each unresolved hierarchy belongs to its least coded binary refinement. Minimality is stable throughout the refinement interval. Source refinement closure then makes valid deletion sets hereditary. The formal cover and uniqueness theorems establish that every feasible hierarchy belongs to exactly one owner and deletion set.
7. **Delay and implementation scope.** The paper derives the polynomial delay and space bounds from finite depth, bounded branching, productivity and published polynomial subroutines. RAM complexity is explained separately from the Lean logical targets. The Python oracle is a readable recomputation of good-split conditions, not a claimed cubic implementation. The leaf-insertion acceleration is outside the main formal targets.

## Independent computational evidence

The primary checker uses a separate set-partition enumeration of all rooted phylogenies. For small event-labelled inputs it enumerates literal reconciliation maps under M1–M3 and the original B1/B2 timing inequalities, rather than assuming the auxiliary-graph test. Its report includes 143 inputs, 2,518 literal-map comparisons, 9,456 gadget comparisons, 807 binary outputs and 1,263 total outputs. The unconstrained five-taxon instance yields all 236 rooted phylogenies.

A separate agent implemented the full rooted-triple-code search. It agrees exactly with the leaf-insertion implementation on 79 test instances: 330 binary and 543 total topologies, without duplicates, including an infeasible contradictory-triple instance. These comparisons corroborate, but do not replace, the mathematical argument.

The integration review reproduced both recorded reports after making the full-code traversal and attached-gene traversal iterative. The GTC prototype solved a 20-taxon complete code with 1,140 attached gadgets, and a separate traversal check reached the same depth with a fixed feasible oracle.

Two other agents independently reviewed the biological reduction and enumeration reasoning. Additional temporary stress checks covered repeated species, incompatible multiple gadgets and refinement closure, with no discrepancy found. Those temporary checks are not used as a substitute for the supplied reproducible reports.

## Formal status

The pinned Lean build and default-kernel Comparator accepted all eight targets. The broader axiom audit checked 339 library and Solution declarations and allowed only `propext`, `Classical.choice` and `Quot.sound`. The metadata records the boundary between the verified formal statements and the paper's algorithmic analysis. NanoDa replay and external submission remain pending.

The submission archive contains exact Challenge/Solution signatures, pinned dependency metadata, the official v0.4 schema, source-audit scripts, independent check reports and the paper. Its SHA-256 manifest verifies the bytes packaged for review.

## Manuscript and release checks

The integration review rebuilt the PDF with Tectonic and visually inspected every page. All seven numbered statements have the target correspondence recorded in `PROOF_CORRESPONDENCE.md`. The eighth submission target is a supporting code-to-oracle bridge.

`checks/static-report.json` records the final source and metadata audit. `checks/results.json` and `checks/triple-code-report.json` record the independent computational checks. Archive integrity is checked against the actual packaged bytes by `checks/package.py`.


## Explicit result status

The result is marked **Claimed** in the README, question record and paper. The original question asks for listing, and the result gives polynomial delay for every valid topology. Counting and uniform sampling are outside the result.
