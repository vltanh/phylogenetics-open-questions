# Source and prior-work audit

- Yi Wang and Kuo-Bin Li define EGMA's fixed pairwise library in § 2.1,
  pp. 245–246. Equation (1), p. 246, divides the weighted sum of recovered
  residue-pair matches by total weight times full MSA length. In § 2.4,
  an insertion shifts one row and adds terminal gaps to maintain width
  in the others. Section 2.5 covers gap deletion, terminal padding and
  removal of terminal all-gap columns. Figure 2 and § 2.6, pp. 247–248,
  define an M rotation of a gap block on a set of rows, including
  nonadjacent rows, within a neighborhood measured in residues. The
  paragraph on p. 252 asks to retain previous iteration information and
  accept several nonoverlapping moves. The draft's main batching
  algorithm is for width-preserving M rotations.
  [Wang and Li 2005](https://doi.org/10.1142/S021972000500103X)
- Wang and Li's AIMSA paper, pp. 143–144, specifies the same denominator
  in § 2.2 and a closely related gap move in § 2.3. It describes independent
  distant windows and one best update within each. Section 2.4 also protects
  regions based on a local objective. This is a precedent for regionwise
  work and differs from maintaining exact candidate gains across commits.
  [Wang and Li 2004](https://doi.org/10.1016/j.compbiolchem.2004.02.001)
- The older Notredame–Holm–Higgins Eq. (1), p. 410, uses the lengths of
  pairwise projections in the denominator. Equation (2) counts shared
  residue-index correspondences. This draft keeps the single full-alignment
  length in EGMA Eq. (1).
  [Original COFFEE paper](https://doi.org/10.1093/bioinformatics/14.5.407)
- GenAlignRefine's Implementation section and Fig. 1 use gap shuffles and
  distributed regional genetic refinement. Zafalon et al. parallelize
  evaluation of COFFEE for a separate genetic algorithm. These provide
  published examples of regional refinement and faster scoring.
  [GenAlignRefine](https://doi.org/10.1186/1471-2105-6-200) and
  [parallel score evaluator](https://doi.org/10.1088/1742-6596/633/1/012084)
- All-state searches for the question ID, EGMA, COFFEE scoring, and batch
  gap refinement located related repository work. PR #432 is a separate
  answer to .1 and studies coordinated arbitrary row realignments
  under a metric score. PR #1007 attributes the original COFFEE objective.
  PR #1446 gives a sparse evaluator and exact score deltas for a local
  HGA profile mutation. PR #1287 addresses a different parallel genetic
  search. The current draft gives exact mixed terms between EGMA
  gap-block edits and round-to-round reuse of other moves' gains.
  [#432](https://github.com/vltanh/phylogenetics-open-questions/pull/432),
  [#1007](https://github.com/vltanh/phylogenetics-open-questions/pull/1007),
  [#1446](https://github.com/vltanh/phylogenetics-open-questions/pull/1446)
  and [#1287](https://github.com/vltanh/phylogenetics-open-questions/pull/1287)
- Theorem 1.5 of Garey, Johnson and Stockmeyer establishes NP-completeness
  of Simple Max Cut. The draft supplies the reduction to disjoint-row
  batches with one eligible menu move per variable row. The pair libraries
  are valid global alignments. Native library generation and the optimum
  over all moves of the historical exhaustive generator are separate
  questions. [Original hardness result](https://doi.org/10.1016/0304-3975(76)90059-1)
