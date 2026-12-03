# Source and prior work

- Yamada, Gotoh and Yamana (2006), p. 3, Equations (1)–(4),
  (9)–(10), Table 1 and Discussion p. 14. Their profile
  move scores depend on the exact projected gap lengths.
  The implementation keeps selected histories instead of the
  full candidate list, a limitation acknowledged on p. 3.
  Equation (9) defines the piecewise score and Table 1 gives
  the tested lines. The draft optimizes this exact fixed-profile
  score. [Original paper](https://doi.org/10.1186/1471-2105-7-524)
- Gotoh (1996), Alignment methods and Fig. 9, p. 835.
  Prrn's doubly nested refinement fixes conserved anchors and
  bundles closely related rows into subfamilies with fixed
  internal alignments. The text explicitly qualifies rigor for
  these shortcuts.
  [Prrn primary source](https://doi.org/10.1006/jmbi.1996.0679)
- Yamada, Gotoh and Yamana (2008), Section 2.1.1 and
  Section 2.2, Tables 2–5. The optional heuristics fix
  conserved columns or identical runs and omit selected
  phylogenetic splits. Step 6(f) accepts strict improvement.
  For piecewise PRIME, BAliBASE time fell from 1.1 million to
  360,000 seconds, with SP scores 0.858 to 0.855 and column
  scores 0.568 to 0.560. The reported PREFAB runtime for
  the main and weighting sets fell from 540,000 to 210,000
  seconds. The long-gap quality scores were 0.657 and
  0.642 in the separate long-gap set.
  [Published follow-up](https://www.jstage.jst.go.jp/article/ipsjtbio/1/0/1_0_2/_article/-char/en)
- Gotoh (1990), Section 2, Equations (6)–(10), pp. 361–362.
  Optimizing separately over affine gap lines yields the
  $O(LIJ)$ pairwise algorithm. Gotoh (1993), pp. 361–370,
  analyzes exact affine profile alignment with pre-existing
  gaps. The present method transfers the piecewise run states
  to profile merges with row-pattern quotienting.
  [Piecewise recurrence](https://doi.org/10.1007/BF02458577)
  [Affine profile algorithm](https://doi.org/10.1093/bioinformatics/9.3.361)
- Kececioglu and Starrett (2004), Theorem 1 and Sections 4–5.
  Theorem 1 gives hardness for exact affine profile merges.
  The algorithm records a history shape and prunes
  affine competitors. In the quotient here the history of a
  weighted pattern pair is one shared piecewise gap regime.
  [Primary paper](https://doi.org/10.1145/974614.974626)
- Carrillo and Lipman (1988), pp. 1075–1080. Pairwise projected
  bounds constrain optimal paths in a full multiple-alignment
  grid. This is the earlier projection-relaxation principle.
  Here the pair scores condition on the regime at a specific
  projected edge or coordinate, and their combination
  directly certifies the proposed profile anchor.
  [Projection bounds](https://doi.org/10.1137/0148063)

The repository and all-state PR audit covered the stable
ID, `PRIME Prrn`, `PRIME anchoring`, `piecewise linear gap`,
`grouping anchoring` and exact natural-affine profile work.
PR #436's source audit already identified the 2008 result.
PRs #586 and #965 address natural-affine profile dominance
and k-group search. PR #949 addresses seeded domain
boundaries. No equivalent piecewise regime grouping and
PRIME certificate algorithm was located in these checks.
[PR #436](https://github.com/vltanh/phylogenetics-open-questions/pull/436)
[PR #586](https://github.com/vltanh/phylogenetics-open-questions/pull/586)
[PR #965](https://github.com/vltanh/phylogenetics-open-questions/pull/965)
[PR #949](https://github.com/vltanh/phylogenetics-open-questions/pull/949)

The exact guarantee holds at fixed profiles, scoring and a
given refinement split. Reweighting or changing the profile
columns requires updated certificates. The package does not
claim equality of the biological benchmark scores or runtime
improvement when integrated in native PRIME.
