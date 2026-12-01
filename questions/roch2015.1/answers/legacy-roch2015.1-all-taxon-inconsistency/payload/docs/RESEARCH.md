# Research and review record

## Question and choice of scope

Catalogue row `roch2015.1` records the conjecture in Section 5 of Roch and Steel
(2015): their six-taxon inconsistency example should extend to every larger number
of taxa. The tractable obstruction is combinatorial. Their likelihood estimates,
small-mutation controls, and locus concentration argument are already written for
arbitrary fixed `n`; the six-taxon restriction occurs in the positive expected
parsimony comparison.

The manuscript supplies a stronger local comparison for arbitrary attached binary
subtrees, then explicitly applies the published analytic estimates. It treats the
symmetric substitution model and unpartitioned ML used in the question. It does
not extend the conclusion to fully partitioned ML or to a general reversible model.

## Primary sources inspected

1. Sébastien Roch and Mike Steel, *Likelihood-based tree reconstruction on a
   concatenation of aligned sequence data sets can be statistically inconsistent*,
   Theoretical Population Biology 100 (2015), 56–62.
   [DOI](https://doi.org/10.1016/j.tpb.2014.12.005),
   [author-hosted full text](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/roch_steel_2015.pdf).
   Proposition 1 supplies the six-taxon coefficient and the Ewens partition
   formula. Claims 1–6 supply the arbitrary-taxon analytic inputs. Section 5 states
   the extension conjecture. These sections were inspected directly.
2. Daniel A. Rickert, Wai-Tong (Louis) Fan, and Matthew W. Hahn,
   *Inconsistency of parsimony under the multispecies coalescent*, Theoretical
   Population Biology 166 (2025), 56–69.
   [DOI](https://doi.org/10.1016/j.tpb.2025.09.004),
   [inspected arXiv version 3](https://arxiv.org/html/2407.02634v3).
   The paper discusses six or more taxa, and its Section 4.3 explicitly calculates
   six-taxon topologies. It credits the earlier concatenated-ML result. The
   inspected text did not provide the arbitrary-subtree NNI factorization or the
   uniform sharp coefficient established here. Its general wording is not treated
   as evidence that the all-taxon idea itself is new.
3. Mareike Fischer, Michelle Galla, Lina Herbst, and Mike Steel,
   *The most parsimonious tree for random data* (2014).
   [Primary preprint](https://arxiv.org/abs/1406.0217).
   Equal expected scores for fair random binary characters are consistent with
   the vanishing local gap at `p = 1/2`; the present comparison requires bias.
4. Walter M. Fitch, *Toward Defining the Course of Evolution: Minimum Change for
   a Specific Tree Topology*, Systematic Zoology 20 (1971), 406–416.
   [Publisher](https://academic.oup.com/sysbio/article-abstract/20/4/406/1673276).
   The classical minimum-extension interpretation of the Fitch score is cited
   background. It is independently checked on the enumerated examples, not
   re-proved for arbitrary graph-labelled trees in Lean.
5. Warren J. Ewens, *The sampling theory of selectively neutral alleles*,
   Theoretical Population Biology 3 (1972), 87–112.
   [DOI](https://doi.org/10.1016/0040-5809(72)90035-4).
   The precise coefficient used here is taken from the explicit specialization
   already given in Roch–Steel, Proposition 1.

The literature search was performed on 29 November 2026. It used the original
paper, citation searches, and the recent primary parsimony paper. It did not
constitute an exhaustive bibliographic or priority determination. The package is
a research draft requiring expert review before a claim of novelty is settled.

## Approaches, corrections, and strengthening

- **Naive addition of taxa was rejected.** Restricting a competing larger tree to
  a six-taxon subset does not control the likelihood contribution of all added
  taxa. The final argument computes both complete resolutions on all leaves.
- **The exact local identity was established first.** The general four-subtree
  score difference factors into two singleton-state determinants. An independent
  check enumerated all 81 Fitch root-state tuples and found exactly four nonzero
  cases. Subtree score/state dependence cancels without assuming independence
  within a subtree.
- **An ambiguity term was corrected during review.** The probability of root set
  `{0,1}` includes the case where both children have `{0,1}`. The recurrence must
  contain `C_L C_R`. The final paper, library, copied Challenge definitions, and
  independent checks all include it.
- **Strict positivity was strengthened to a sharp uniform lower bound.** The
  initial bias induction gave a positive coefficient at all taxon counts. A
  second invariant places normalized profiles in a preserved triangle and yields
  `A_T - B_T ≥ q-p` for every nonleaf subtree when `p ≤ q`. Its bilinear vertex
  certificates give `gamma(C,D) ≥ 1/60`, with two cherries attaining equality.
  A weaker bound decaying with `n` was superseded and is not used.
- **The likelihood comparison uses a common trial parameter.** Subtracting
  optimized bounds at different trial values can introduce an additional
  logarithmic ratio term. Taking `q0 = P_Z/c` for both comparisons gives exactly
  the scalar theorem in Section 5 and avoids any omitted term. The parent agent
  reviewed the resulting inequalities against Roch–Steel's Claim 1.
- **Formal scope was kept explicit.** The Lean proof is rooted in finite tree
  enumeration, and the numerical transfer is substantive. The paper separately
  identifies the published stochastic inputs. An abstract conditional assertion
  that merely assumes the desired phylogenetic result was not substituted for
  the combinatorial work.

## What remains

The new deterministic arguments and the published-input application are complete
as mathematical drafts. All 30 targets passed the pinned Lean build, axiom audit and default Lean Comparator. NanoDa and independent human review remain pending. The exact boundary is
documented in the paper and metadata.

Further research could classify all equality cases of the sharp coefficient,
give effective mutation and species-branch thresholds in `n,r`, formalize the
Ewens/MSC probability model and Fitch optimality, or extend the comparison beyond
the symmetric first-order regime. No such extension is claimed here. In
particular, the size-independent coefficient does not imply a single mutation
parameter works for all taxon counts.
