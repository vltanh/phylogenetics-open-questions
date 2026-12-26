# Source audit

Primary sources checked on November 29–30, 2026.

## Original question and recurrence

Berger and Stamatakis, *Aligning short reads to reference alignments and trees*, Bioinformatics 27 (2011), 2068–2075, DOI [10.1093/bioinformatics/btr320](https://doi.org/10.1093/bioinformatics/btr320).

- Section 5 proposes selecting among equally scoring per-query candidate alignments using ML placement scores.
- Section 2, equation (1), assigns a nonmatching diagonal cost 3 and an insertion transition `I(i,j)=D(i,j−1)+3`. The main matrix takes the minimum over diagonal, reference deletion, and insertion. Repeated insertions are therefore allowed.
- For columns without CGAP, reference-gap opening costs 2 and extension costs 1. No CGAP occurs for the all-A, gap-free reference family.
- The surrounding text says query insertions are deleted rather than adding all-gap reference columns. The placement likelihood consequently contains only retained query characters.
- Section 2.1 searches the last query row, allowing reference prefix and suffix overhangs but requiring every original query base to be consumed (kept or discarded).
- The author-hosted [preprint](https://cme.h-its.org/exelixis/pubs/Exelixis-RRDR-2010-9.pdf) has identical needed equations. Both agents independently inspected this recurrence; the coordinator also inspected its page image.

The normalized trace model gives explicit reference-gap steps their affine run cost and encodes free outer reference gaps by the start/finish offsets. For a monotypic reference, changing an offset cannot change costs or per-site emissions. For m >= 1 an insertion-only trace can start at the first reference column (a free reference prefix) and repeatedly use the insertion transition; it is not dependent on allowing a last-row endpoint at column zero.

The mathematical recurrence has no minimum-retention rule. The nonempty `A C^b` family gives an example with one retained base. Erasure follows when the candidate set contains the erasing trace at the same placement parameters. A finite subset of ties can exclude that trace. The likelihood calculation uses a positive reference likelihood and independent site emissions that agree across copies of the all-A reference pattern. The paper discusses GTR with gamma rate variation as a placement model. The quantitative `1/4` emission bound is for JC.

## Closest subsequent methods

1. Sun and Buhler, *PhyLAT: a phylogenetic local alignment tool*, Bioinformatics 28 (2012), 1336–1344, DOI [10.1093/bioinformatics/bts158](https://doi.org/10.1093/bioinformatics/bts158), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC3465089/). Sections 2.1–2.3 define joint phylogenetic alignment/placement likelihood and an EM-like local optimization, with a distinct gap model. These established ideas are credited, and no new general likelihood DP is claimed here.
2. Berger and Stamatakis, *PaPaRa 2.0: A Vectorized Algorithm for Probabilistic Phylogeny-Aware Alignment Extension*, [technical report](https://cme.h-its.org/exelixis/pubs/Exelixis-RRDR-2012-5.pdf). A probabilistic gap model and optional expansion of the reference alignment change the original setting.
3. Alachiotis, Berger and Stamatakis, *Coupling SIMD and SIMT architectures to boost performance of a phylogeny-aware alignment kernel*, BMC Bioinformatics 13 (2012), 196, DOI [10.1186/1471-2105-13-196](https://doi.org/10.1186/1471-2105-13-196). The methods text explicitly says its defaults differ from the 2011 defaults.
4. The [official software page](https://cme.h-its.org/exelixis/web/software/papara/index.html) and `sim82/papara_nt` source at commit `242b717d5e64ff5614dd3f365bcbd809f3d991af` were inspected to avoid attributing the old recurrence to the later program. The later `stepwise_align.h` uses a different score-maximization kernel. It was not run.

Matsen, Kodner, and Armbrust describe cancellation of sites with unknown query states in placement likelihood calculations. Their placement score compares positions for a fixed query alignment. [pplacer](https://doi.org/10.1186/1471-2105-11-538)

## Novelty boundary

Discarding mismatches, missing-data likelihood, ordinary dynamic programming, conditional emission products and JC pruning are established concepts. The proposed contribution for review is their exact consequence for the explicit 2011 all-ties suggestion: complete primary kept-count spectra at every positive penalty relation, unconditional mismatch removal among all primary ties, and the uniform sharp JC likelihood factor across arbitrary finite reference trees. Targeted searches on PaPaRa, equal-score candidates, ML placement, query deletion and PhyLAT found no matching theorem. This is not an exhaustive novelty proof.
