# Published protein alignments across duplications and rearrangements

## Scope of dialign-t.4

DIALIGN-T's Results and discussion, p. 12, notes that ordinary gap-insertion alignments can omit homologies after duplications or translocations. It proposes applying rearrangement-aware genomic alignment ideas to protein alignment algorithms. References 22 and 3 at that point are ABA and Shuffle-LAGAN. The proposal concerns aligning related protein regions when the observed domain copy number or order varies among proteins. The wording allows protein aligners other than DIALIGN and asks for alignment of extant proteins. [Subramanian et al. (2005), p. 12 and refs. 22 and 3](https://doi.org/10.1186/1471-2105-6-66)

## Published resolution

**ABA** uses a possibly cyclic directed graph of homology blocks, with a path for each input sequence. It builds and simplifies the graph from local alignment evidence. Each path retains the input coordinates and their order, while different paths can pass through shared blocks in different orders. A path can also revisit a shared block to represent homologous duplicated regions within one input. A local multiple alignment can be extracted along a shared edge or path of edges. [Raphael, Zhi, Tang and Pevzner (2004), Fig. 2, pp. 2336–2339 and Methods, pp. 2344–2345](https://doi.org/10.1101/gr.2657504)

The ABA case study uses BLAST local alignments from SWISS-PROT proteins Q82U13, ETR1_ARATH, PHY2_SYNY3 and Q7MD98. Figure 8B shows the reordered segments in the cycles that express the Response_reg–GAF and EAL–GAF/GGDEF shuffles. Table 1, row 4 gives a GGDEF self-alignment with two occurrences in Q7MD98 in the same four-protein graph. This witnesses both aspects on one set of protein inputs. Figure 9 gives a separate 16-protein example where cycles join repeated conserved parts of AMP-binding domains. [Raphael et al. (2004), pp. 2340–2341, Figs. 8–9 and Table 1](https://doi.org/10.1101/gr.2657504)

**ProDA** takes unaligned protein sequences and returns a collection of local multiple alignments indexed by the input intervals. It extracts multiple pairwise local hits, splits overlapping hits that span adjacent copies of a repeat, and then clusters and aligns shared fragments. Each output block has its own alignment, so the same protein can supply distinct repeat copies and no common order is required across blocks. The flow in Figure 1 and Methods steps 1–7 explicitly implements this approach. [Phuong, Do, Edgar and Batzoglou (2006), Fig. 1 and Materials and Methods](https://doi.org/10.1093/nar/gkl511)

The Results evaluate repeat configurations C1a–C3 and shuffled-domain subset C4 in BAliBASE 2.0 reference set 6. On the 70 shared test instances retained after program failures, Table 1 reports Viterbi ProDA residue sensitivity of 0.51 on C3 and 0.47 on C4, compared with 0.10 and 0.12 for DIALIGN 2.2. These values concern the stated sample and metric. [Phuong et al. (2006), Results, Testing methodology and Table 1](https://doi.org/10.1093/nar/gkl511)

The two papers represent correspondences among observed protein segments. Dating a duplication or translocation on a species tree is a separate inference problem.

## Source release

The Debian source manifest pins the ProDA 1.0 upstream archive with SHA-256 `439a93bf35e1a29ac1d5dde51e61f2cb174618596afaaaaa27d33a8ea1868a08`. A build with the Debian 1.0-14 packaging patches aligned synthetic proteins with domains in the orders AB, BA and AAB. Its local A block contains both copies from AAB, and its B block occurs after A in AB and before A in BA. The ABA result rests on the original graph and table in the published case study. [ProDA 1.0 source archive](https://deb.debian.org/debian/pool/main/p/proda/proda_1.0.orig.tar.gz) · [Debian source manifest](https://deb.debian.org/debian/pool/main/p/proda/proda_1.0-14.dsc) · [ABA paper](https://doi.org/10.1101/gr.2657504)

## Related approaches

- Shuffle-LAGAN's glocal objective constrains the order of anchor matches in one genomic input and allows rearrangements in the other. Its original evidence is pairwise genomic alignment, and detection of duplications is asymmetric. This establishes the genomic precedent of DIALIGN-T reference 3. [Brudno et al. (2003), §§2.1–2.2.3](https://doi.org/10.1093/bioinformatics/btg1005)
- DIALIGN-TX combines individual pairwise fragment alignments into a globally consistent multiple alignment. Its progressive guide tree and conflict graph refine how such fragments are selected. [Subramanian, Kaufmann and Morgenstern (2008), Fig. 1 and §§2–2.2](https://doi.org/10.1186/1748-7188-3-6)
- Alignments that preserve the original sequence order can still accommodate some tandem-repeat copy-number changes. One such method explicitly distinguishes its global output from the within-protein repeat-copy relationships that a repeat-aware representation can show. [Szalkowski and Anisimova (2013), Fig. 2](https://doi.org/10.1093/nar/gkt628)
