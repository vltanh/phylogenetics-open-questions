# Research checkpoint

**Status: Partial; 2026-11-30.** The exact-information specialization is complete at the mathematical-draft level. The source-reviewed Lean development, paper, certifier and Palomar interfaces agree on their central finite statements. Repository and literature exclusions are recorded in RESEARCH.md.

Established:

- Necessary and sufficient positive/negative identification conditions for arbitrary finite row lengths.
- Explicit same-answer split and merge witnesses.
- Target-free consistency/uniqueness certification.
- Exact unweighted Vertex Cover reduction on genuine ordered sequence instances, with optimum `5m−2+vc(G)` and support size at most three.
- Independent finite checks and pinned, independent submission environments.

Outstanding verification: Lean elaboration/kernel checking, printed axiom dependencies, Comparator and NanoDa; independent human mathematical and publication-priority review. No proof hole is hidden in the library or Solution.

Outstanding original-question work: determine useful pair selection under uncertain posterior matches, control the effect of estimation error, analyze randomized/adaptive selection, and connect certificates to the quality of FSA's annealing output. These require a probabilistic reliability model and are not inferred from the noiseless theorem.

The first proposed weighted hardness construction was replaced by the stronger unweighted guard reduction. Further exploratory work was timeboxed after obtaining this characterization, algorithm and hardness result. Continue from these statements rather than reopening excluded questions already attempted elsewhere in the repository.
