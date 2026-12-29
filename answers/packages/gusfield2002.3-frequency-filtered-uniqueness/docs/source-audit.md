# Source and scope audit

Audit date: **2026-11-29**. Target row: **`gusfield2002.3`** in the repository's `questions.tsv`.

## Original question and its experimental model

1. **Dan Gusfield (2002), “Haplotyping as Perfect Phylogeny: Conceptual Framework and Efficient Solutions,” RECOMB, pp. 166–175.**
   - Primary corrected author manuscript: <https://www.cs.columbia.edu/4761/papers/gusfield-hap.pdf>.
   - The concluding discussion raises a probabilistic uniqueness conjecture with an `m log m` scale.
   - Our result is a conditional theorem for a frequency-filtered model. We do not identify it with every possible unfiltered coalescent interpretation of that conjecture.

2. **Ren Hua Chung and Dan Gusfield (2003), “Empirical Exploration of Perfect Phylogeny Haplotyping and Haplotypers,” COCOON, LNCS 2697, pp. 5–19.**
   - Primary author manuscript: <https://csiflabs.cs.ucdavis.edu/~gusfield/llncshap.pdf>.
   - **Version inspected:** the 15-page author PDF downloaded on the audit date. Its internal page 8 has **§4, “Generating the Test Data”**; internal pages 9–10 have **§6.1, “Uniqueness of the solution: a strong phase transition.”** These locators refer to that manuscript, not necessarily to proceedings pagination.
   - §4 generates `2n` haplotypes and randomly pairs them into `n` genotype vectors. Our uniform permutation experiment represents exactly pairing without replacement.
   - §6.1 states a **5% minimum-allele rule**, describes low uniqueness without the restriction, and observes a sharp empirical transition. Our hypothesis explicitly requires **both** allele shores to contain at least `ceil(0.05 * 2n)` copies, following the paragraph's least-frequent-allele interpretation.
   - The source also describes the restriction using the number of descendant leaves below a mutation edge. An edge-only lower bound without the complementary allele bound would be weaker; our theorem's two-sided hypothesis is stated explicitly throughout.
   - Our bound is uniform and conservative. It does not derive the empirical transition near a few dozen individuals.

## Established ingredients and related work

3. **Vineet Bafna, Dan Gusfield, Giuseppe Lancia, Shibu Yooseph (2003), “Haplotyping as Perfect Phylogeny: A Direct Approach,” Journal of Computational Biology 10, 323–340.**
   - DOI: <https://doi.org/10.1089/10665270360688048>.
   - Primary copies: <https://csiflabs.cs.ucdavis.edu/~gusfield/pp.pdf> and <https://cseweb.ucsd.edu/classes/sp05/cse291-a/doc/pp.pdf>.
   - **Theorem 13** supplies the both-homozygotes uniqueness criterion. This package credits and reproves that criterion. It is not presented as a new result.
   - The paper also supplies direct PPH algorithms and representations of all solutions, so generic claims of a first efficient PPH algorithm would be incorrect.

4. **Peter Damaschke (2003), “Fast Perfect Phylogeny Haplotype Inference,” FCT, LNCS 2751, 183–194.**
   - DOI: <https://doi.org/10.1007/978-3-540-45077-1_18>.
   - Primary institutional abstract: <https://research.chalmers.se/en/publication/1741>.
   - The abstract explicitly claims high-probability reconstruction under population assumptions with sample size close to a lower bound. We therefore make no claim to be the first probabilistic theorem about PPH inference. Full-text details were not used as premises of our proof.

5. **Eran Halperin and Richard M. Karp (2004), “Perfect Phylogeny and Haplotype Assignment,” RECOMB.**
   - DOI: <https://doi.org/10.1145/974614.974617>.
   - Primary manuscript archive: <https://citeseerx.ist.psu.edu/document?doi=6bfb6a5906c0b50ab6f4569258abb9e6ae6bbf45&repid=rep1&type=pdf>.
   - Appendix Theorem 5 treats high-probability reconstruction under lower bounds on each distinct complete haplotype's probability and masking assumptions. The root agent inspected the primary manuscript; a subsequent fetch by the package agent returned HTTP 403.
   - Our lower bound concerns **allele shores**, not every distinct haplotype. We condition on an arbitrary finite compatible matrix and randomize only its matching. Those are materially different hypotheses and sample spaces.

6. **Tamar Barzuza, Jacques S. Beckmann, Ron Shamir, Itsik Pe'er (2004), “Computational Problems in Perfect Phylogeny Haplotyping: Xor-Genotypes and Tag SNPs,” CPM, LNCS 3109, 14–31.**
   - Primary manuscript: <https://acgt.cs.tau.ac.il/wp-content/uploads/2017/02/xpph-cpm.pdf>.
   - **Theorem 1** explicitly states the four-gamete characterization used as the formal compatibility predicate.
   - **§2.3**, proceedings pp. 23–24 (PDF pp. 10–11), empirically reports roughly frequency-dependent, site-count-independent sample requirements for sufficiently frequent alleles in the XOR-genotype model. Our qualitative independence from site count was therefore empirically anticipated. Our theorem concerns full genotypes and provides an explicit finite bound.

## Mathematical contribution and what remains open

The proposed contribution is a direct proof that the minimal shores of a complement-closed compatible split family are pairwise disjoint, coupled to an exact permutation/injection count and the existing homozygote criterion. The resulting bound is uniform over all compatible finite matrices with the specified allele floor. A naive union over sites or column pairs carries an unnecessary dependence on site count; the minimal-shore family removes it.

The literature search did not identify this exact finite-matching bound. This is a bounded literature audit, not a certification of historical novelty. The structural fact and matching formula are elementary; the paper claims their explicit source-model consequence, not invention of classical split compatibility or homozygote uniqueness.

The following remain outside the result:

- Unfiltered coalescent uniqueness, including its dependence on mutation-rate conditioning or a fixed number of segregating sites.
- A sharp sample threshold or explanation of the source's small observed transition.
- A necessary-and-sufficient characterization of all uniquely phased genotypes.
- Missing data, recombination, sequencing errors, or XOR-genotype uniqueness.
- Unique latent tree refinements; the theorem concerns each individual's unordered haplotype pair.

## Formal fidelity

The library uses literal binary matrices, genotype dosages, chromosome permutations, state-shore membership, and finite event counts. The deterministic phase criterion is reproved without assuming the desired conclusion in an interface. The matching count is derived through equal permutation fibers and an explicit equivalence between pair-avoiding injections and injections into individual indices with independent Boolean positions. The main theorem is a union bound over the actual minimal shores.

The formal compatibility definition is the classical four-gamete characterization, with its tree equivalence cited rather than reproved. Uniform permutations and uniform unordered matchings agree because every matching has the same multiplicity; the formal experiment is the former. The explicit exponential inequality is in Lean; the prose asymptotic interpretation is not a separate formal limit theorem. No Lean compilation, kernel axiom audit, or Comparator run has occurred.
