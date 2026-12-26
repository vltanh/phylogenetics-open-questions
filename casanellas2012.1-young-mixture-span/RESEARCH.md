# Research record — casanellas2012.1

Date: 2026-11-29. **Question status: Partial. Family results: Claimed.** Scope: mathematical/source review and complete uncompiled proof drafts.

## Selection and duplicate audit

The selected repository base is `0960bcc7ac47dc7e28b8be676aaefecac5665507`. The `casanellas2012.1` row asks whether the equality of mixture and invariant tensor spaces extends to other permutation groups. Its notes explicitly list `S3` acting on three of four states.

A local all-ref text scan found no previous question directory or attempted-result note for `casanellas2012.1` or `casanellas2011.1`. The coordinator independently screened 213 all-state PRs and 228 remote heads without a matching question attempt. This audit concerns repository work; it is not an assertion of exhaustive literature novelty.

We selected the whole Young-subgroup class, not an isolated four-state calculation. For state blocks `B_a`, the result covers `G = product Sym(B_a)` at every positive leaf count. The explicit `3+1` and `2+2` cases have no state with trivial stabilizer, so they are not supplied by the source’s free-point sufficient criterion. The `2+1+1` action, in contrast, already has a free point and is not claimed as a newly settled case.

## Primary sources and exact interpretation

1. **Casanellas, Fernández-Sánchez and Kedzierska (2012), The space of phylogenetic mixtures for equivariant models.** [DOI and full text](https://doi.org/10.1186/1748-7188-7-33).
   - Preliminaries allow arbitrary internal degrees and define the actual finite hidden-state Markov formula.
   - Example 4 specifies invariant root vectors and matrices commuting with the permutation action.
   - Definition 8 takes arbitrary complex linear coefficients. The stochastic version requires coefficients to sum to one, without imposing nonnegativity.
   - Lemma 10 identifies the linear/affine mixture spaces. Theorem 17 covers the five named standard models; Proposition 13 supplies the free-point criterion.
   - Our algebraic theorem over any characteristic-zero field includes the source’s complex setting. Our real positive result supplies a signed affine statement matching its normalization convention.

2. **Casanellas and Steel (2017), Phylogenetic mixtures and linear invariants for equal input models.** [DOI](https://doi.org/10.1007/s00285-016-1055-8), [author PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/mixtures.pdf), [arXiv](https://arxiv.org/abs/1602.04671).
   - Theorem 1 and Lemma 7 supply the prior one-block partition/triangular method and the arbitrary-state Jukes–Cantor case.
   - That case is credited explicitly. The new scope here is independent permutations in arbitrary state-color blocks, with block-specific resets and finite realizable-pattern truncation. The fixed-stationary-distribution equal-input model in that source is a different, narrower parameter family.

3. **Casanellas, Fernández-Sánchez and Michałek (2017), Local equations for equivariant evolutionary models.** Advances in Mathematics 315, 285–323; [arXiv](https://arxiv.org/abs/1512.07174).
   - Example 3.4 already identifies the `A4` and `S4` equivariant parameter models with Jukes–Cantor.
   - Therefore the simple `A4` versus `S4` one-/two-orbit obstruction is prior context, not a new result in this package. The catalogue’s `A4` note should not be used to imply novelty for that obstruction.

4. **Casanellas and Fernández-Sánchez (2025), Phylogenetic Invariants: From the General Markov to Equivariant Models.** [DOI](https://doi.org/10.1137/24M1644821), [primary full text](https://arxiv.org/html/2310.18053v4).
   - Its discussion continues to state the mixture equality for particular groups. The reviewed material did not supply the arbitrary Young-subgroup theorem.

Targeted primary-source searches and comparison with these papers found no prior theorem covering the full colored-block result. A human literature review remains appropriate before journal submission.

## What is established

- A faithful proper rooted-tree model, including the one-leaf case and suppression of singleton copy hubs/unary joining roots.
- Exact classification of Young orbits by the color at every leaf and the equality relation of its state word.
- A nonnegative normalized proper tree for every colored flag, with explicit nonzero scalar `product_b |B_color(b)|^(-1)`.
- Finite triangular inversion on the **realized** pattern poset; all group-invariant tensors are generated, even when state blocks are small.
- Exact dimension equal to the number of realized colored patterns and the complete coefficient-equality characterization.
- For every permutation group, not merely Young groups, an explicit same-topology positive replacement for each nonnegative stochastic model: smooth root and edges with one epsilon, then use `e+2 ≤ 2n` Lagrange evaluations.
- Equality for the real strictly positive span and its signed affine hull.

## Johnson extension: Claimed family result

Reopening the literal question confirmed that the original Young theorem was a **Partial** answer to the all-group classification. We then examined the natural `S_m` action on two-subsets. The new result settles its three-taxon mixture space for every `m ≥ 6`: fixed-space dimension 16, all-tree mixture dimension 15, a complete eight-term additional equation, and an explicit 15-star reconstruction algorithm. The exact count matrix is derived by partitioning actual hidden pairs into internal, mixed and outside pairs. Its inverse is certified by a polynomial identity valid for all `m`, not inferred from finite numeric ranks.

The action is 2-closed, proved through reconstruction of ground-point stars. This classical fact is not claimed as new. It shows that the new obstruction cannot be dismissed as the already known A4/S4 equality of edge parameter spaces. Positive stochastic parameters have the same 15-dimensional span; signed affine mixtures are its mass-one slice. The normalized tensor `1 + triangle-orbit indicator` is strictly positive, invariant and outside that span.

Additional primary-source screening:

- **McBee and Penttila (2016), Remarks on Hadamard conjugation and combinatorial phylogenetics**, Australas. J. Combin. 66(2), 177–191, [publisher PDF](https://ajc.maths.uq.edu.au/pdf/66/ajc_v66_p177.pdf). The complete PDF was read, including Section 6. It establishes the association-scheme/Bose–Mesner framework for evolutionary models. It does not contain the Johnson 15/16 mixture-space calculation. That framework is credited.
- **Ramras and Donovan (2011), The automorphism group of a Johnson graph**, SIAM J. Discrete Math. 25(1), 267–270, [DOI](https://doi.org/10.1137/090765596). The Johnson automorphism theorem is prior context. Our self-contained two-subset proof is included solely to establish that the counterexample action is 2-closed.
- Searches combining Johnson action/scheme, equivariant mixtures, association-scheme phylogenetic linear invariants and Krein parameters did not locate the new all-tree hyperplane theorem. This is a bounded novelty screen, not a certification that no prior result exists.

All of these have complete matching Lean source proofs. No compilation has been run.

## Parked alternatives and remaining work

The compatible-edge-ideal question `casanellas2011.1` was screened first. Its edge ideals use **thin, Schur-block flattenings in the invariant tensor space**; replacing these by ordinary flattening rank conditions would change the question. Ordinary tree tensor-network ideal generation is already in the literature, including Ye–Lim, *Tensor network ranks*, Corollary 8.9 ([author PDF](https://www.stat.uchicago.edu/~lekheng/work/tnr.pdf)), and Hoşten–Paul–Schmidt–Skurt, *Equations of Tree Tensor Network Varieties* ([arXiv:2608.19071](https://arxiv.org/html/2608.19071v1)). We did not package a rediscovery or claim to settle the equivariant sum-of-ideals problem.

For the chosen question, a characterization of **all** permutation groups remains open here. We disprove sufficiency of 2-closure, but do not characterize the additional conditions or classify coherent configurations. The Johnson result is restricted to three taxa; no all-taxon pruning theorem is claimed. We also do not characterize convex mixtures, optimize the number of components of an arbitrary invariant tensor, prove an efficient-in-`n` algorithm, or analyze statistical identifiability. The positive interpolation bound is per actual boundary model and keeps its topology fixed.

The submission still requires Lean elaboration, a transitive axiom audit, Comparator/NanoDa execution, and independent human mathematical and novelty review. Those steps were deliberately not performed under the no-compilation instruction.

## Packaging correction during the Johnson update

Final source inspection found that the original target generator split theorem headers at the first `:=`, including named arguments inside binders. It was replaced by balanced-delimiter extraction. All 31 Challenge/Solution statements are regenerated from complete source headers and checked for exact agreement; explicit regression checks cover named arguments. The substantive mathematical proofs were unaffected. Lean compilation remains unexecuted.
