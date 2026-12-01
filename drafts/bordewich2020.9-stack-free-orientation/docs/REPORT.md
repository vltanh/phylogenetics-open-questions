# Proof and verification report

## Original question and contribution

Dagstuhl §5.1 item 7, p. 150 asks for polynomial-time recognition. Huber et al. restate the problem in §6, p. 23 of the published JCSS paper. The catalog splits the Dagstuhl item into tree-child and stack-free questions. The 2026 tree-child hardness theorem applies the stronger child condition. An instance excluded by that class may have a stack-free orientation.

Theorem 1 bounds every topological cut by the number of leaves plus the number of reticulation-parent leaves and stack arcs. Theorem 4 uses full incoming neighbour sets and separator orders to minimize the number of stacks and return an orientation. Corollary 5 gives an FPT algorithm in the leaf count plus stack budget, including fixed-leaf instances of unbounded level. A general polynomial-time algorithm or a hardness proof still remains to be found.

The existing repository catalog, open and closed PR titles and bodies, and primary literature were searched for stack-free orientation, equivalent edge constraints, minimum stacks, leaf and width parameters, and the duplicate Huber question. Huber et al. already give FPT in level, and the closely related degree-list DP of Garvardt et al. supplies the ordering technique. The paper records these dependencies and the distinction between the unary degree predicate and the pairwise cost.

## Checks performed

- Tectonic built the four-page PDF. The resulting manuscript was checked using PDF text extraction.
- The independent edge-direction oracle and the bag algorithm agreed for each of the 174 root edges of every connected, simple, binary input with a nonempty leaf set on at most eight vertices, up to unlabelled isomorphism. The 21 graphs have 931 feasible rooted orientations. Every one of their 15,481 predecessor-closed subsets satisfied the sharper cut inequality. Nine of the graphs require a positive number of stack arcs. Eight root positions were infeasible.
- Two variants of a subdivided tetrahedron were also checked individually at all 20 root positions. These small examples overlap the preceding enumeration. A graph with two leafless pendant blobs returned infeasible. Two-leaf strips with one through six layers returned zero-stack witnesses that passed independent graph, degree and acyclicity validation.
- Compared the nine library, Challenge and Solution statements, including binders. Checked comparator names, submission metadata, and the Palomar static source policy. The Challenge carries independent copies of the definitions.
- The source proofs of `prefix_bound`, `path_bound`, `input_width`, `sharp_cut`, `strip_level`, `compatible_cost_iff`, `table_exact`, and `state_bound` end in `sorry`. The final all-root decision implication has a proof script. Lean compilation, proof auditing and the Comparator were deferred.
- The Lean definitions include acyclicity, root subdivision, running intersection, edge ownership, bag-order constraints and an exact-cost form of the dynamic recurrence. The time accounting and published decomposition construction are supplied in the paper.
