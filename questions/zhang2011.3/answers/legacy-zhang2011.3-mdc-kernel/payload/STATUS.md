# Status

**Partial** for catalogue question `zhang2011.3`.

**Claimed mathematical result:** Complete, singly labelled, rooted binary MDC parameterized by total extra-lineage score has a kernel with at most `3k` taxa and `k` genes, explicit exact optimum preservation and lifting, and a single-exponential parameter algorithm. The strict-consensus structural theorem is published background. No priority certification is asserted.

**Established in source review:** the literal lineage score arguments; consensus deficit bound; `m>k` scan; multifurcation incidence identity; linear factor-taxa bound; disjoint regrafting identity; product minima; Bellman certificate soundness. Exact implementation checks passed on the recorded finite families.

**Not executed:** Lean compilation, elaboration, kernel or axiom extraction; Comparator; NanoDa; external Palomar submission.

**Published negative boundary:** For Zhang's incomplete-input convention, `DC(G,S) = DC(G,S restricted to L(G))`, a rooted triplet has cost zero or one according as it is displayed or not. The identity reduction from MINRTI transfers the W[2]-hardness of Byrka–Guillemot–Jansson (2010), Corollary 4. Thus a general FPT algorithm for arbitrary incomplete inputs would imply FPT = W[2]. This is credited published background, not a new theorem or a Lean formalization of parameterized complexity. The statement does not concern unreduced full-species-edge scoring.

**Not settled by this package:** multi-copy labels; useful restricted incomplete-coverage classes; a smaller universal complete-input kernel; lower bounds against other kernelization rules; fully formalized consensus construction and nested assembly; program refinement and bit-complexity proofs.

**Next direction:** identify restricted taxon-coverage conditions that avoid the published incomplete-input hardness. The present `m>k` scan cannot be reused directly: a zero-cost incomplete gene identifies only a restriction of the species tree.
