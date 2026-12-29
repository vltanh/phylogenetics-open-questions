# Source conventions and scope

[Dan Gusfield, RECOMB 2002](https://www.cs.columbia.edu/4761/papers/gusfield-hap.pdf) assumes a known all-zero ancestor on p. 168. The conjecture on p. 172 concerns high probability of uniqueness above $m\log m$ individuals for $m$ sites. Here $m$ counts segregating sites and high probability means a limit of one. There is no frequency restriction in the conjecture. The genealogy is the neutral constant-size Kingman coalescent with no recombination and infinite sites.

The source's forbidden gametes for the known ancestor are $01,10,11$ together in a pair of columns. Equivalently the one-shores are laminar. Each column labels the edge subtending its one-shore. Duplicate columns may label the same edge. A competing resolution must have the same genotype for each person and site. The private mutation construction changes the relation between the affected columns, so unordered haplotype pairs and mutation clusters both distinguish the solutions.

## How sites are sampled

* [Yun S. Song, Chapters 1 and 2](https://people.eecs.berkeley.edu/~yss/Pub/CMPG_lecture_notes.pdf) gives the Kingman construction. Each pair merges at rate one. Exchangeability justifies a fixed pairing of labelled copies. The paper derives the mean holding times and the pair law, which are inputs to the Lean result about measurable clade lengths.
* [Richard R. Hudson, ms manual, p. 6](https://gtpb.github.io/PGDH19/assets/msdoc.pdf) distinguishes independent placement of a fixed number of sites from conditioning on that number under a fixed rate. In the latter experiment conditioning reweights holding times. Given the mutation counts by epoch, the identities of merging pairs remain uniform. The paper derives the probabilities for the lineage of a copy and its partner. Lean uses these recurrences to calculate the probability of a private mutation together with a separating site.
* [Chung and Gusfield, Sections 4 and 6.1](https://csiflabs.cs.ucdavis.edu/~gusfield/llncshap.pdf) describe the simulations on pp. 8 to 10 of the author manuscript. There are $2n$ copies paired at random into $n$ genotypes. The authors observe low unfiltered uniqueness. Their 5% rule is expressed using descendant counts and least frequent alleles. For the positive theorem the minimum count applies to both shores of each site. A derived allele floor alone allows rare ancestral alleles.

## Related results

[Bafna, Gusfield, Lancia and Yooseph, Theorem 13](https://doi.org/10.1089/10665270360688048) gives the both-homozygotes criterion. The paper derives it directly in the dosage convention, where heterozygotes have dosage one. [Barzuza et al., Theorem 1 and Section 2.3](https://acgt.cs.tau.ac.il/wp-content/uploads/2017/02/xpph-cpm.pdf) state the four-gamete criterion and report a weak dependence on site count in XOR-genotype simulations. The pairing bound here concerns full genotypes.

[Damaschke](https://doi.org/10.1007/978-3-540-45077-1_18) studies probabilistic haplotype reconstruction. [Halperin and Karp, Appendix Theorem 5](https://doi.org/10.1145/974614.974617) impose frequency conditions on complete haplotypes and consider masking. A complete haplotype can be rare even with both alleles frequent at every site.

The estimates do not locate the empirical transition, address missing data or sequencing errors, or count refinements of a latent genealogy.
