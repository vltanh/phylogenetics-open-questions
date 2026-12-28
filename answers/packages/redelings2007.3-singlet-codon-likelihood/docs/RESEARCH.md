# Research record for redelings2007.3

## Exact source scope

Redelings and Suchard (2007), Conclusion, p. 17, ask for the likelihood of a singlet alignment that uses codon frequencies and distinguishes synonymous from nonsynonymous changes. The issue with the codon model is its need for unbroken codons. On pp. 3–4 the existing joint model factors as an alignment prior times a substitution likelihood in Eq. (1). The latter is conditional on a nucleotide alignment with ancestral wildcard rows. Ordinary independent-column reversible substitution makes the root unidentifiable there. The conditional model addresses the requested conditional term and explicitly allows a separate prior on root orientation. [Original paper](https://doi.org/10.1186/1471-2148-7-40)

The proposed model accepts any number of rows on a supplied tree. Its only local grouping choice is a supplied phase per row. It uses a joint codon proposal from each actual ancestral triplet and independent masses for insertion letters and padding, then regroups the child row. It sums over substitutions and unknown letters under this conditional law. A full joint substitution and indel CTMC, inference over alignment or unknown phases, and empirical estimation of the model parameters remain separate problems. The number of live variables can grow with the tree even though the number of columns contributes linearly at fixed tree size.

## Published work and exact overlap

García Mesa, Zhu and Cartwright (2024), Materials and Methods, Model, Figs. 2–3, compose a reference-to-query codon substitution transducer with nucleotide indels. The full FST accepts a complete, unambiguous sense-codon reference and uses a shortest path to infer a pairwise alignment. Its gap process allows starts and ends inside codons with nucleotide units. The paper's following marginal-model paragraphs derive position-specific nucleotide distributions from the codon kernel while taking query emissions to be independent given the corresponding reference codons and positions. Discussion, final two paragraphs, describes a multiple-alignment wrapper that aligns to a reference and collapses insertions following a guide tree. The authors leave refinement using a score consistent with the full FST to future work. [COATi paper](https://doi.org/10.1093/molbev/msae117)

In the official v1.0.0 release, `fst_alignment` rejects `--score`. The marginal implementation's `alignment_score` evaluates a supplied pairwise alignment with codon-derived singlet terms and gap contributions. These operations give a published pairwise precedent. [Full FST source](https://github.com/CartwrightLab/coati/blob/0250d0c7a62430c0ac94a7447e02eb6c02dce8ee/src/lib/align_fst.cc#L45-L52), [marginal score source](https://github.com/CartwrightLab/coati/blob/0250d0c7a62430c0ac94a7447e02eb6c02dce8ee/src/lib/align_marginal.cc#L373-L450)

Ranwez et al. (2011), Methods, “Alignment Score”, derive a multiple-alignment sum-of-pairs objective with reading-frame penalties. The 2018 version speeds up evaluation of the sum-of-pairs score. The score addresses frameshift-aware alignment and uses a different objective from a normalized tree likelihood over internal codons. [MACSE](https://doi.org/10.1371/journal.pone.0022594), [MACSE v2](https://doi.org/10.1093/molbev/msy159)

Lin, Jungreis and Kellis (2011), Methods §2.1, use two phylogenetic triplet models for scoring a given alignment. They assume independent in-register codon sites and marginalize gaps or ambiguities at those sites. The proposal construction here explicitly transmits coordinates to triplets that can belong to a different group in the child. [PhyloCSF](https://doi.org/10.1093/bioinformatics/btr209)

Westesson et al. (2012), “Connection to Felsenstein's pruning algorithm” and “Amino acid distributions”, give a general transducer formulation and evaluate an amino-acid branch model. This is a broad computational precedent for tree state summation. The cited application does not supply the particular fixed-alignment codon-to-singlet law or the column-width bound proved here. [Westesson et al.](https://doi.org/10.1371/journal.pone.0034572)

## Verification

The exact rational checks compare the scan with independent chronological triplet proposal enumeration on synthetic trees. They cover inside-triplet gaps, independent insertions, virtual positions, unequal phases, empty rows, support conditioning and the root-orientation example. Lean proves normalized finite distributions and the column-step identities. The manuscript supplies the interval arrangement and its complexity.
