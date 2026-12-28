# Selection and stopped routes

Review date: 29 November 2026. Catalogue base:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Selected question and contribution

`svdquintets.1` asks whether the valid-split flattening-rank characterization
extends from four to five taxa under an MSC with a relaxed clock. The original
source is Richards (2022), DOI
[10.1101/2022.06.01.494348](https://doi.org/10.1101/2022.06.01.494348).
Its publisher-supplied abstract describes empirical support for the rank
claim. The catalogue places the question in Section 5, page 14.

The selected route gives a concrete obstruction under population-specific
JC69 rates: changing one ancestral rate makes a true five-taxon split have
full row rank 16. The same distribution retains the expected quartet ranks.
The structural contrast between rooted cherries and other true two-leaf
splits explains the failure and supports a larger class of cases. This is
more useful than an unexplained numerical rank discrepancy.

The model and all numerical parameters are explicit. The source record
distinguishes the retrieved 2021 Richards thesis model and official 2022
abstract from the inaccessible full 2022 manuscript. The result is not
presented as a proof of inconsistency of every SVDquintets scoring rule.

## Repository overlap screen

Targeted searches of open and closed PRs found no `svdquintets.1` package.
Related quartet work, including PR
[#8](https://github.com/vltanh/phylogenetics-open-questions/pull/8), and the
likelihood-consistency package in PR
[#103](https://github.com/vltanh/phylogenetics-open-questions/pull/103), is
credited as related work rather than repeated. The four-taxon rank theorem
is not contradicted: every four-leaf marginal in the witness passes its
correct rank-10 check.

## Approaches stopped or narrowed

- The initial strict-clock witness had rank 10 on both valid splits. It did
  not disprove the proposed extension and was retained as a control.
- Multiple varying ancestral rates produced an obstruction, but one changed
  rate suffices. The simpler witness is used in the paper and formal draft.
- A practical scoring inconsistency claim would require a score reversal,
  not only full rank at the truth. No such claim is inferred from rank alone.
- A generic large-tree rank conjecture was narrowed to the precise
  two-leaf-split structural question, for which the witness, rooted-cherry
  symmetry, and marginalization give a defensible result.

Parallel agents selected `smrt.3` and `wascher2021.5`, each with its own PR.
Pooled-error and terminal-diffusion PoMo routes were stopped after overlap
with BadTrIP (2018) and Mikula--Vogl (2024) was found. Existing work from the
first batch (`metal.1`, `pomo.1`, `ane2011.4`) was not reopened.

The novelty check is targeted, not exhaustive. No original-author endorsement
or complete resolution of SVDquintets algorithm design is claimed.
