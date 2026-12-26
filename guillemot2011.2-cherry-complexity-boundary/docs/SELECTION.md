# Selection and novelty screen

Review date: 29 November 2026 (America/Chicago; 30 November UTC).

## Selected question

`guillemot2011.2` asks for structurally restricted MUL-tree classes admitting useful algorithms for SMRT and related problems. It is in the catalogue's **Tree characterization, compatibility and reconstruction** family. The original source is Guillemot, Jansson and Sung, *Computing a Smallest Multilabeled Phylogenetic Tree from Rooted Triplets*, IEEE/ACM TCBB 8(4), 1141–1147 (2011), DOI [10.1109/TCBB.2010.77](https://doi.org/10.1109/TCBB.2010.77).

The 213-entry PR inventory from this research round and the shared checkout were screened for the question identifier and SMRT/MUL-caterpillar work. No existing package or recorded PR for this structural question was found. This is a bounded repository and literature screen, not a guarantee that no unpublished or differently indexed work exists.

The problem was chosen after older Leclerc directions were excluded or deferred. The deliverable is an all-size exact characterization, a normal form, a sharp structural hardness boundary, and a stronger input-restricted inapproximability result. It is a partial resolution of the broad catalogue question.

## Original-source interpretation

The complete seven-page [author-hosted 2011 paper](https://www.df.lth.se/~jj/Publications/smallest_MUL_tree8_TCBB_2011.pdf) was read. The package uses its existential-copy semantics: different triplets may choose different leaf copies. All specified taxa must be present. Duplication cost is the number of leaves minus the number of distinct labels. Binary output suffices for the original optimization, and the structural question here explicitly concerns binary output.

The important pre-existing results are:

- Lemma 3: acyclic tree-partition size equals dichromatic number minus one.
- Proposition 1: the common-anchor construction `R_D = {zu|v : u→v}` with every nonanchor label protected.
- Proposition 2: a general reduction removing protection by introducing extra labels.
- Theorem 2: hardness and inapproximability of acyclic coloring.
- The paragraph before Section 4: minimum-duplication supersequence is equivalent to directed feedback vertex set, credited to Fellows–Hallett–Stege.

The package does **not** claim these constructions or the string equivalence as new. Its contribution is the unconditional nearest-anchor palette bound when arbitrary taxa repeat, eliminating protected labels in the original common-anchor instance without a label blowup. The exact optimum, anchor-only normal form, two-cherry hardness and approximation-factor transfer follow from that bound plus the explicitly reconstructed original-style arms.

## Related work checked

1. Fellows, Hallett and Stege (2003), *Analogs & duals of the MAST problem for sequences & trees*, Journal of Algorithms 49(1), 192–216, DOI [10.1016/S0196-6774(03)00081-6](https://doi.org/10.1016/S0196-6774(03)00081-6). Publisher metadata/abstract and the original 2011 citation were available. The former author's old full-text link is no longer a paper. We therefore rely on the 2011 primary statement for the credited string equivalence, and include the elementary ordered-pair explanation. No new general supersequence result is asserted.
2. Byrka, Guillemot and Jansson (2010), *New results on optimizing rooted triplets consistency*, DOI [10.1016/j.dam.2010.03.004](https://doi.org/10.1016/j.dam.2010.03.004), and Byrka's author thesis. The MinCaterpillar reduction deletes triplets and uses feedback arcs; this package duplicates leaves and retains every triplet.
3. Chen, Liu, Lu, O'Sullivan and Razgon (2008), DOI [10.1145/1411509.1411511](https://doi.org/10.1145/1411509.1411511). The published directed-feedback-vertex-set FPT algorithm is background, not a new algorithm in this package.
4. Hassanzadeh, Eslahchi and Sung (2014), [*Do Triplets Have Enough Information to Construct the Multi-Labeled Phylogenetic Tree?*](https://doi.org/10.1371/journal.pone.0103622). This concerns information loss and heuristic reconstruction; the package makes no biological identifiability claim.
5. Van Iersel, Jones and Weller (2024), [*When Three Trees Go to War*](https://doi.org/10.24072/pcjournal.419). Its input consists of whole caterpillar trees. Whole-tree embeddings require consistent copy choices across multiple triplets, unlike the existential triplet constraints used here.

Targeted searches for common-anchor MUL-tree/dichromatic characterizations and two-cherry SMRT hardness did not locate the new unrestricted statement. The source paper's exact constrained result is disclosed prominently; novelty should still receive conventional expert review before publication.

## Throughput decision

The initial one-cherry/DFVS identification alone was judged too close to the explicitly known string result for a separate paper. Work proceeded only after the unrestricted common-anchor theorem and the one-versus-two-cherry hardness boundary were established. Unfinished and excluded older routes are preserved in `RESEARCH_CHECKPOINT.md`.
