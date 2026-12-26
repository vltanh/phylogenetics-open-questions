# Literature and source access

## Original question

The repository catalogue `questions.tsv`, row `cavender1981.4`, records a question
from James A. Cavender, *Tests of phylogenetic hypotheses under generalized models*,
Mathematical Biosciences 54 (1981), 217–229,
[DOI](https://doi.org/10.1016/0025-5564(81)90087-0), section “A fourth model?”,
pp. 227–228. It combines character-specific edge lengths and asymmetric transition
probabilities, excludes constant patterns 0 and 15, and allows π to vary by character.

The full original paper was **not accessed**. DOI/ScienceDirect and the linked
Elsevier text-mining endpoint did not expose usable full text. OpenAlex and Crossref
confirmed metadata; OpenAlex listed no open full-text location. Targeted author/title
searches did not locate an accessible author scan. This is a source-access limitation,
not evidence that no scan exists. The catalogue retains a partial scope.

## Primary sources actually inspected

1. Joseph Felsenstein, *Confidence limits on phylogenies with a molecular clock*,
   Systematic Zoology 34 (1985), 152–161.
   [DOI](https://doi.org/10.1093/sysbio/34.2.152),
   [accessible scan](https://citeseerx.ist.psu.edu/document?doi=195d23452e491f6c9babb7b3a9804e2d226a038f&repid=rep1&type=pdf).
   The introduction describes Cavender's best-versus-next parsimony statistic
   and the earlier unrestricted worst-case construction. The present theorem
   explicitly includes selection of the best tree.
2. Joseph Felsenstein, *Phylogenies from molecular sequences: inference and reliability*,
   Annual Review of Genetics 22 (1988), 521–565.
   [DOI](https://doi.org/10.1146/annurev.ge.22.120188.002513),
   [accessible scan](https://kevintshoemaker.github.io/EECB-703/Felsenstein%20-%201988%20-%20Phylogenies%20from%20molecular%20sequences%20inference%20an.pdf).
   Pages 537–539 describe the parsimony score-gap test, and distinguish all sites,
   varying sites, and informative sites. Historical numeric constants must be
   compared under the same ascertainment convention.
3. Marta Casanellas and Mike Steel, *Phylogenetic mixtures and linear invariants
   for equal input models*, Journal of Mathematical Biology 74 (2017), 1107–1138.
   [DOI](https://doi.org/10.1007/s00285-016-1055-8),
   [author manuscript](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/mixtures.pdf),
   [arXiv](https://arxiv.org/abs/1602.04671).
   Section 2 gives the stationary equal-input kernel, and published Proposition 2
   gives its random-cluster equivalence. Proposition numbering differs in an
   earlier preprint. The present finite identity is also proved directly from
   the quartet Markov sum, so this background is not an unproved formal bridge.

## Novelty and exclusions

The root agent checked the existing question directories and the most recent 100
pull requests, including bodies: no Cavender question was already assigned or
packaged. This avoids duplicating known repository work; it is not an exhaustive
literature-priority certificate.

The claimed contribution is **not** the classical binomial test, elementary
stochastic domination, or the equal-input/random-cluster representation. It is the
precise uniform theorem combining arbitrary per-site frequencies and edges,
nonconstant ascertainment, both wrong splits, and explicit conditional histories,
with exact selected-winner error size. Targeted searches did not locate that exact
joint statement. Specialist priority review and the original 1981 text remain
outstanding.

## Deferred work

- Verify the original fourth-model test definition and ascertainment protocol
  directly against pp. 227–228 before claiming full historical closure.
- A formal supremum statement for strictly positive, finite branch lengths.
- Nonstationary root laws, informative-only ascertainment, optional stopping,
  arbitrary dependent characters with only marginal model constraints, and
  multispecies-coalescent or network interpretations are outside this theorem.
- Mathematical/source review is complete at the draft level; Lean elaboration and
  independent kernel checks remain pending by instruction.
