# Source and novelty audit

Inspected 2026-11-29. This is a targeted audit, not a certification of exhaustive historical novelty.

## Catalogue question

`macse.1`, General and specialized alignment, theoretical open problem, 2011. The catalogue asks for exact handling of insertion frameshifts (FS+) in multiple coding-sequence alignment. The requested source location is “Design and Implementation / Model simplifications”, page 6.

**Primary source:** Vincent Ranwez, Sébastien Harispe, Frédéric Delsuc and Emmanuel J. P. Douzery, *MACSE: Multiple Alignment of Coding SEquences Accounting for Frameshifts and Stop Codons*, PLoS ONE 6(9):e22594 (2011), <https://doi.org/10.1371/journal.pone.0022594>. Full text: <https://pmc.ncbi.nlm.nih.gov/articles/PMC3174933/>.

The source distinguishes deletion-induced and insertion-induced frameshifts. Its approximation represents the latter by an incomplete codon facing a real codon deletion. It discusses retaining extra nucleotides opposite a ghost codon, explains the difficulty of using local gap-open/close formulas, and prefers exact handling. It does **not** prescribe the pair projection adopted here as a full model.

## Prior work credited

1. John Kececioglu and Dean Starrett, *Aligning Alignments Exactly*, RECOMB 2004, pp. 85–96, <https://doi.org/10.1145/974614.974626>. Author-hosted paper: <https://www2.cs.arizona.edu/~kece/Research/papers/KS04.pdf>. Exact affine sum-of-pairs profile merging is already NP-complete, with shape-based exact algorithms. Neither this hardness result nor ordinary shape DP is new here.
2. Dean Matthew Starrett, *Optimal Alignment of Multiple Sequence Alignments*, Ph.D. dissertation, University of Arizona (2008), <https://www.cs.arizona.edu/~kece/papers/KS03.pdf>. Despite its filename, this URL serves the 2008 dissertation. Chapter 5, §5.1 describes the ordered partition induced by rightmost letters. This supports the ordinary timestamp baseline. The thesis has one author; it is distinct from the two-author 2004 paper.
3. Vincent Ranwez et al., *MACSE v2: Toolkit for the Alignment of Coding Sequences Accounting for Frameshifts and Stop Codons*, Molecular Biology and Evolution 35(10):2582–2584 (2018), <https://doi.org/10.1093/molbev/msy159>, full text <https://pmc.ncbi.nlm.nih.gov/articles/PMC6188553/>. The update describes improved scoring, progressive construction and two-cut refinement. The inspected text does not establish equivalence to the ghost-transparent rule or resolve the exact FS+ representation issue.
4. Safa Jammali et al., *Aligning coding sequences with frameshift extension penalties* (2017), <https://doi.org/10.1186/s13015-017-0101-4>, full text <https://pmc.ncbi.nlm.nih.gov/articles/PMC5374649/>. This supplies a pairwise scoring and alignment method with frameshift extensions. Its existence prevents treating pairwise frameshift support itself as new.

## Claimed contribution for review

The complete continuation-equivalence characterization for the explicitly defined ghost-transparent affine model, including independent private-pair writes, the product formula for arbitrary directional opening degeneracies, and the exact loss of ordinary timestamp coherence. The profile-merging recurrence is a standard construction supplied with a concrete correctness proof and implementation to make the model usable for further research.

No matching theorem was found in the targeted primary-source searches. Publication priority remains unverified. The package does not claim to close the original `macse.1` problem.

## Required model bridge

- Determine which whole-codon, partial-codon, ghost and real-gap columns are legal in a biological FS+ model.
- State when a fragment is FS+ against one partner but FS− against another.
- Specify whether partial/partial and partial/whole columns reset amino-acid gap continuity.
- Preserve raw nucleotide payloads and allow annotation choices to be reconsidered during refinement.
- Prove that a chosen pair projection matches the intended objective. Replacing abstract residues by partial codons is not a proof.

Only after that bridge can one test whether the private-write construction is biologically realizable or whether additional coherence yields a smaller exact state space.
