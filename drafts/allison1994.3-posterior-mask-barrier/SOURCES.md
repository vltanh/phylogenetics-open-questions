# Source audit (29 November 2026)

1. **Allison and Wallace (1994).** *The posterior probability distribution of
   alignments and its application to parameter estimation of evolutionary trees
   and to optimization of multiple alignments*, J. Mol. Evol. 39, 418–430.
   DOI: https://doi.org/10.1007/BF00160274
   Author full text: https://www.cantab.net/users/mmlist/ll/Publications/1994JME/
   The publisher PDF confirms that, on p. 422, instruction probabilities
   in the one-state calculations are independent of context, with equal
   insertion and deletion probabilities. The Conclusions on p. 429 propose
   windowing to reduce quadratic work and identify repeats and transpositions
   as possible failures of posterior concentration. The three-phase model
   in this note permits only terminal overhangs and one contiguous paired block.

2. **Allison, Wallace and Yee (1992).** *Finite-state models in the alignment of
   macromolecules*, J. Mol. Evol. 35, 77–89.
   DOI: https://doi.org/10.1007/BF00160262
   Author precursor: https://www.allisons.org/ll/Publications/1990.148.TR/
   The precursor's “A Fast Approximate Algorithm” section explicitly deletes
   cells outside a window around an optimal alignment and studies the captured
   mass empirically. Finite-state alignment and optimal-path windows predate
   this research note and are credited as background.

3. **Jean-François Gibrat (2018).** *A short note on dynamic programming in a band*,
   BMC Bioinformatics 19, 226.
   https://doi.org/10.1186/s12859-018-2228-9
   https://pmc.ncbi.nlm.nih.gov/articles/PMC6003146/
   Gives random-walk-based band selection and an O(N^(3/2)) algorithm in a
   long-read setting. This is a relevant predecessor to the parked one-state
   random-walk idea. We claim neither the original random-walk model nor its
   characteristic square-root band width.

The exact fixed three-phase model, disjoint-diagonal count, sharp arbitrary-mask
tradeoff and formal draft are developed here. Targeted searches for alignment
posterior windowing and repetitive-string band bounds did not identify this
exact statement. These searches are not an exhaustive novelty review.

# Repository overlap check

`origin/research/alignment-estimation-20261129` already studies Waterman raw
candidate growth, Kececioglu trace obstructions, Gusfield MST-diameter bounds,
Akutsu pseudocount transfer and Zhai GeoPIP segmentation. The alignment-theory
branch contains the Vinzant and SATé-II work. None is reused as a new claim here.
The score-loss result for Rognes’s ParAlign concerns best-score local
alignment under an affine gap model. Here the result concerns retained posterior
mass of complete histories in a fixed probabilistic source.
[ParAlign draft](https://github.com/vltanh/phylogenetics-open-questions/pull/117)
