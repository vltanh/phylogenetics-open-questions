# Source and prior-work audit

- Cao, Shen and Gong's 2005 paper, Definitions 6–7 on p. 5708, specifies
  beam width as fragment length and beam length as the number of rows
  crossed. Algorithm 3 on p. 5710 uses the strongest beam as a cut and
  concatenation point. The outlook on p. 5711 asks to refine alignments
  with BTA and improve BTA. The draft takes the proposed placements as
  input and optimizes feasible coexistence of whole candidate blocks.
  [Original article](https://doi.org/10.1109/ICMLC.2005.1527954)
- The authors' 2010 implementation abstract reports recursive alignment
  refinement and a BTA Huffman-tree method. The full 2010 paper by Cao,
  Xiao and Peng defines expanded candidates and same-stage candidate
  comparisons in §§ 2.1–2.3, pp. 36–37. Section 2.3 keeps the stronger or
  longer of two reversed-order placements and also permits expert-supplied
  beams. Section 3 uses current beam weights to change later input order.
  Equation (2), p. 38, divides additive beam area by rows times alignment
  columns. Theorem 1, p. 39, concerns convergence of monotone retained
  scores. Theorem 2 considers per-beam SP with match-only DNA scoring.
  [Implementation DOI](https://doi.org/10.1109/ICCMS.2010.26) and
  [DC-BTA paper](https://doi.org/10.4028/www.scientific.net/KEM.439-440.35)
- Kececioglu's 1993 maximum-trace result, §§ 2–3, uses individually
  weighted residue pairs and excludes mixed cycles. Its bounded-length
  hardness already covers arbitrary edge weights. Kececioglu et al.'s
  Generalized Maximum Trace objective, § 2, credits whole blocks and
  supports parallel edges. Theorem 2 and § 2.1 give the trace
  criterion and exact integer formulation. With a single star of
  pairwise edges per offset, each disjoint-occurrence beam is one weighted
  block. This maps the additive objective to their exact framework.
  The compressed precedence algorithm works directly at whole-beam
  resolution and the full-height rate optimizer uses alignment length as
  well. Corel, Pitschi and Morgenstern's § 2.1 summarizes
  maximum-weight pairwise fragment chaining.
  [Trace paper](https://www2.cs.arizona.edu/~kece/Research/papers/K93a.pdf),
  [Generalized Maximum Trace](https://doi.org/10.1016/S0166-218X(00)00194-3)
  and [pairwise chaining](https://doi.org/10.1093/bioinformatics/btq082)
- Alimonti and Kann give hardness for Independent Set on graphs of maximum
  degree three in Theorem 3.2, p. 127. The draft reduces from that class.
  Its reduction uses two reversed occurrence rows per graph edge, and is
  multiplicative for either objective. [Original hardness result](https://doi.org/10.1016/S0304-3975(98)00158-3)
- The catalogue and all-state pull-request searches for the question ID,
  paper ID, beam-through refinement and trace or anchor terms turned up
  related packages. #1320 gives the effect of changing the source pair.
  #926 keeps the focal fragment fixed and optimizes its consistent
  witness score. #1430 studies merging two already aligned profiles.
  #947 certifies an optimal score under a fixed all-row anchoring plan.
  #869 records the published route to a maximum-weight trace of local
  pairwise matches. The draft optimizes the selection of movable cuts or
  whole partial-height beams from a fixed set of candidate placements.
  [#1320](https://github.com/vltanh/phylogenetics-open-questions/pull/1320),
  [#926](https://github.com/vltanh/phylogenetics-open-questions/pull/926),
  [#1430](https://github.com/vltanh/phylogenetics-open-questions/pull/1430),
  [#947](https://github.com/vltanh/phylogenetics-open-questions/pull/947) and
  [#869](https://github.com/vltanh/phylogenetics-open-questions/pull/869)
