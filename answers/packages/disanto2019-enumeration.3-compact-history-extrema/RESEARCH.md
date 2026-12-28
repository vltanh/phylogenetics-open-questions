# Question selection and source audit

Audit date: 2026-11-29. Catalogue base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Selected question

`disanto2019-enumeration.3`: characterize labeled topologies with the largest and
smallest compact-history counts. The 2019 paper reports evidence for n ≤ 15 but
leaves the general maximum and minimum open. The complete maximum classification
has a short finite-object proof uniform in n; the same injection gives a sharp
separation for noncaterpillars. This is a characterization with a broad scope,
not a computation for a fixed number of taxa.

The main directories and the directory inventory of PRs #5–104 were checked:
no prior directory or PR for this question was found at selection time. Existing
work on deep coalescence and caterpillar coalescent-history spectra concerns
other quantities and was excluded.

## Primary sources checked

1. Disanto and Rosenberg (2019), *Enumeration of compact coalescent histories for
   matching gene trees and species trees*, J. Math. Biol. 78, 155–188.
   DOI: https://doi.org/10.1007/s00285-018-1271-5
   Author PDF: https://rosenberglab.stanford.edu/papers/DisantoRosenberg2019-JMathBiol.pdf
   Proposition 6 handles arbitrary gene/species pairs; Corollary 7 gives the exact
   matching-tree subtree capacities used here. Section 3.3 has finite evidence;
   Section 6 states the extremum question. The present paper explicitly credits
   the capacity characterization and does not claim it as new.
2. Wu (2016), *An algorithm for computing the gene tree probability under the
   multispecies coalescent and its application in the inference of population tree*.
   https://academic.oup.com/bioinformatics/article/32/12/i225/2240615
   Introduces CompactCH. Its algorithm is prior work, not the present contribution.
3. Stanley (2015), *Catalan Numbers*, Cambridge University Press.
   https://doi.org/10.1017/CBO9781139871495
   Publisher page and excerpt checked for the standard Catalan model and evaluation.
4. Rosenberg and Degnan (2010), *Coalescent histories for discordant gene trees and
   species trees*. https://doi.org/10.1016/j.tpb.2009.12.004
   Author PDF: https://rosenberglab.stanford.edu/papers/RosenbergDegnan2010-TheorPopBiol.pdf
   These are coalescent-history counts; they must not be conflated with compact counts.
5. Lappo and Rosenberg (2024), *A lattice structure for ancestral configurations
   arising from the relationship between gene trees and species trees*.
   https://doi.org/10.1016/j.dam.2023.09.033
   Read as a fallback candidate, not developed or claimed in this package.

Targeted searches for compact-history maxima, Catalan/population-history extrema,
and later work, together with the authors' publication list, found no later
published resolution of the maximizer question. Absence from these searches is
not an independent novelty certification.

## Attempts and pivots

- **Rosenberg 2010.2/.3/.4:** reviewed broad extremum/determinant questions.
  Their known subclasses and general recursions did not immediately yield a
  novel uniform result. Parked before making a claim. What remains is the
  unrestricted upper extremum and the structure of discordant maximizing pairs.
- **Lappo 2021.3:** a path-through-configuration count can use a product of linear
  extension counts and forest hook lengths. This is a plausible direct application
  of classical tools, but it is newer and was not developed after the stronger
  older compact-history route was found.
- **Compact-history maximum:** postorder-prefix injection proves the Catalan bound;
  the second cherry gives strictness, so the maximum side is complete.
- **Strengthening:** inserting zero and two yields a Catalan-size excluded family;
  the balanced-four core plus pendant spine has exactly this complement. The
  second-largest count is therefore determined at every size.

## Remaining questions

The minimum half of `disanto2019-enumeration.3` remains open. The source's proposed
recursive minimizer family is not proved here. This package also leaves the full
classification of all shapes attaining the second-largest value open. No claim
about coalescent-history maxima, likelihood maxima, or efficient gene-tree
probability computation is inferred from a compact-count extremum.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The counts concern compact matching histories on rooted binary shapes. The Catalan index follows the number of internal vertices. The result determines maxima and leaves the global minimum open.
