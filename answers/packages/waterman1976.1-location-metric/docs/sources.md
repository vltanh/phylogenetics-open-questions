# Which location cost enters the metric?

[Waterman, Smith and Beyer](https://dornsife.usc.edu/msw/wp-content/uploads/sites/236/2023/09/msw-014.pdf) assign identical weights to shifts of the same transformation on p. 369. On p. 370 the metric takes the larger of the minimum forward and reverse costs. Section 6 on pp. 380–381 compares the transformation cost with the information in a mutation instruction and identifies the missing location term. The note on p. 386 explains why reordering can fail with overlapping operations.

The [indexed abstract of Reichert, Cohen and Wong](https://eurekamag.com/research/000/018/000018186.php) describes spacing, operation type and details and a restriction on mutations at the same site. Waterman et al. attribute the exclusion of multiple hits to p. 45 of [Wong et al.](https://pubmed.ncbi.nlm.nih.gov/4602291/). The [1973 article](https://doi.org/10.1016/0022-5193(73)90088-X) and [1974 follow-up](https://doi.org/10.1016/0010-4825(74)90006-7) supply historical context. The explicit codes in the [draft](paper.pdf) count preceding copied letters. Their boundary conventions and probabilities are modeling choices.

## Scope of the construction

- Theorem 5 gives a direct metric on words of arbitrary finite length with a location fee for each replacement block. Each input and output occurrence is processed once. The trailing matching run is free.
- Theorem 6 accepts a supplied pass cost, including any prescribed location and terminal fees. The metric permits a fresh pass through each intermediate word. A site can be hit again in another pass.
- Theorem 7 preserves the best individual passes for a supplied score table. It needs a bounded triangle deficit for a uniform fee to suffice. A finite table of finite scores has this property. The symmetric direct scores must separate words for the least admissible fee in the theorem to yield a metric.

## Related methods

[Allison, Wallace and Yee](https://www.allisons.org/ll/Publications/1992.JME/) use state to price mutation instructions, including indel continuations. [Mohri, Section 4](https://cs.nyu.edu/~mohri/pub/edit.pdf) gives shortest-path computations for weighted automata. [De la Higuera and Micó, Definition 4 and Theorem 1](https://rua.ua.es/server/api/core/bitstreams/971ce86e-18ff-4e77-a70d-7f2a515352f2/content) normalize a single edit by the larger of the word lengths immediately before and after it. The direct location metric uses a run of unchanged positions.
