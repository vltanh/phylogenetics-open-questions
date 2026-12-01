# Scope and verification

- Lemma 1 gives shared-sibling deletion and reconstruction for both witness classes. For binary output the proof keeps the two-donor limit at each picking step.
- Lemma 2 charges disjoint pendant paths of switched cherries to unary vertices after deleting nonselected donor arcs. The polynomial pretest rejects too many bottom internal vertices. This bounds the number of unresolved vertices using the path parameter.
- Lemma 3 cites the published multi-parent oracle for binary inputs and supplies a separate strictly binary temporal oracle using bounded edits, bounded treewidth and global time-consistency. Theorem 4 branches over binary refinements, constructs a full witness, and bounds the number of input rows in a negative certificate under the refinement-list hypothesis.
- Corollary 5 uses the bottom-vertex cap to control all refinement lists after exhausting shared siblings. The two rank-one families show respectively that initial row counts and polytomy counts may grow, and that depth can grow at fixed maximum degree even after preprocessing.
- Theorem 6 calculates the exact multi-parent optimum and proves nonexistence in the strictly binary model for the star of individually requested cherries.

## Checks performed

Tectonic compiled the five-page paper, and its theorem headings were extracted from the PDF. A second research agent reviewed the cherry bound, temporal witness conventions and depth example. For the standalone package, static inspection accepted the source policy, formalization metadata, comparator targets, and all nine matching signatures.

The small-instance program branches on binary refinements and implements the binary-profile oracle by exhaustive cherry picking. It compared its decision with direct nonbinary picking for 3,072 profile, budget and output-mode combinations on two through five taxa. Both positive results and negative results were included. For every returned graph, a separate checker verified degrees, tree-child status, the actual temporal labels, the budget and simultaneous display of each row in a switching. The tests also confirmed an indegree-three witness and checked the star-family ranks and binary exclusion through eight donors. These checks do not benchmark the meta-theorem runtime.

The Lean model records input cluster hierarchies, root, arcs, indegrees, excess rank, time labels, branching depth, refinement lists and machine-level constructive FPT conclusions. All nine library proof bodies remain unfinished; the Challenge placeholders are additional. No Lean compilation, kernel audit or comparator execution was run.

The general decision and construction questions in rank alone and in rank plus maximum degree remain open.
