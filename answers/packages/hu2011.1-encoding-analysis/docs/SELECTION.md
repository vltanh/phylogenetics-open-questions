# Alignment-free question selection

Catalogue snapshot: `0960bcc7ac47dc7e28b8be676aaefecac5665507`, inspected 29 November 2026.
The `gene-tree` / `Alignment-free tree inference` family contains 79 questions,
of which 46 are labelled theoretical. The first research batch uses separate
directories and separate pull requests.

## Priority

| Order | Question | Why selected | Intended outcome and boundary |
| --- | --- | --- | --- |
| 1 | `hu2011.1` | A 2011 request for mathematical analysis; an exact characterization can cover all genome sizes and all state-dependent DCJ event rates. | Characterize when every adjacency indicator admits an exact Markov projection. This addresses a model foundation, not the statistical consistency of all three original ML encodings. |
| 2 | `bromberg2016.2` | A 2016 request to extend survival-based distances to mismatches; the observable transformation can yield an explicit calculation and a heterogeneity diagnostic. | Recover finite mixtures from population mismatch-survival bins under an explicit sequence model. The complete SlopeTree filtering and scoring pipeline requires separate work. |
| 3 | `allman2017-statistically.1` | A 2017 request for explicit indel corrections; cancellation in centered word statistics offers a finite exact route. | Derive observable moment identities from an indel channel, and characterize their identifiable parameters. An expected-value identity alone does not establish consistency from a single long sequence. |

All three were assigned to different research agents. At selection, their exact
question IDs had no existing directory in the snapshot and no matching pull
request found by repository searches. The related k-mer PR #27 concerns
`durden2019.3` (quartet distances under the coalescent), a different question and
observation model. This check is evidence against duplicate project work, not a
claim of exhaustive novelty certification.

## Older and overlapping directions not selected

- `tang2003.1`: subsequent work by the original authors already treats unequal
  gene contents. A new contribution would require a narrower unresolved model
  and comparison with later rearrangement algorithms. See Tang and Moret,
  *Phylogenetic reconstruction from gene rearrangement data with unequal gene
  contents* (WADS 2003), listed on
  [Moret's publications page](https://cs.unm.edu/~moret/papers.html).
- `tang2003.2`: improving inversion-median computation is a broad algorithmic
  program with an established exact and heuristic literature. No proved new
  algorithm was available in this batch; no hardness result is claimed here.
- `hu2011.2`: gene-loss and duplication extensions already appear in
  [Lin et al. (2013)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3712796/) and
  [the 2017 variable-length encoding work](https://doi.org/10.1186/s12864-017-4129-0).
  Reimplementing those extensions would not satisfy the selection objective.
- A single-rate negative-binomial formula is already in
  [Morgenstern, Schöbel and Leimeister (2017)](https://doi.org/10.1186/s13015-017-0118-8).
  [Slope-SpaM (2020)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7010260/) already
  estimates distances from the decay of word matches. Neither formula is
  presented as a new result in this batch.
- [Hera et al. (WABI 2025)](https://doi.org/10.4230/LIPIcs.WABI.2025.16), with a
  later [2026 journal version](https://doi.org/10.1186/s13015-026-00299-9), already
  derives substitution/deletion/insertion estimators. The selected indel work
  must distinguish its actual observable, sequence-composition assumptions and
  estimation regime from that result.
- [Biller, Guéguen and Tannier (2015)](https://doi.org/10.1186/1471-2105-16-S14-S7)
  already gives exact uniform-DCJ moment formulas. The selected gene-order work
  investigates the converse with arbitrary state-dependent rates; it does not
  claim the known uniform one-adjacency calculation as new.

## Research and verification policy for this batch

Only proved statements belong to the manuscripts' theorem lists. Model-to-statistic
bridges must be explicit, and every new numbered result must have a corresponding
Lean statement with the same hypotheses. The proof files are reviewed drafts:
compilation, kernel verification and Palomar execution are separate checks and
are not claimed. Each package records its own verification and remaining scope.
