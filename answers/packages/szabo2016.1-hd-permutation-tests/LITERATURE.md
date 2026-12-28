# Literature and novelty audit

Research date: 2026-11-29. This is a documented search, not a proof of absence
from the literature. Repository history and candidate ranking are recorded
separately in `RESEARCH_SELECTION.md`.

## Original question and antecedent

- Adrienn Szabó, *Approaches to Efficient Multiple Sequence Alignment and Protein
  Search*, PhD thesis, 2016, [DOI](https://doi.org/10.15476/elte.2016.008).
  The authored thesis is also readable in a [full-text transcription](https://doczz.net/doc/8033020/approaches-to-efficient-multiple-sequence-alignment-and-p...).
  Sections 5.4 and 5.6 distinguish the automated subtree search from its missing
  statistical evaluation. The statistic is prevalence of at least one HD dyad
  per row, not the number of dyad copies or positional conservation. The source
  proposes neutral independent point mutations; it does not state a known-root
  conditional permutation test.
- István Miklós and Zoltán Zádori (2012), *Positive Evolutionary Selection of an HD
  Motif on Alzheimer Precursor Protein Orthologues Suggests a Functional Role*,
  [DOI](https://doi.org/10.1371/journal.pcbi.1002356), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC3271017/).
  This is genuine prior statistical work on motif turnover and phylogenetic
  dependence. It uses evolutionary simulation for a specified application.
  The present package does not claim to originate testing HD prevalence.

## Credited background

- Parvez Anandam, Elfar Torarinsson, and Walter L. Ruzzo (2009), *Multiperm:
  shuffling multiple sequence alignments while approximately preserving
  dinucleotide frequencies*, Bioinformatics 25:668–669,
  [DOI](https://doi.org/10.1093/bioinformatics/btp006).
  Shared alignment-column shuffling is prior art. Multiperm's constrained
  approximate dinucleotide-preserving randomization is not claimed to be our
  uniform finite-group null.
- Jesse Hemerik and Jelle Goeman (2018), *Exact testing with random permutations*,
  TEST 27:811–825, [DOI](https://doi.org/10.1007/s11749-017-0571-1),
  [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC6405018/).
  Finite group randomization and the identity-containing Monte Carlo test are
  established. Our finite proofs and implementation specialize this theory.
- Belinda Phipson and Gordon K. Smyth (2010), *Permutation p-values should never
  be zero*, [DOI](https://doi.org/10.2202/1544-6115.1585).
  The plus-one correction and careful finite-sample calibration are credited.
- Jeffrey Bosboom et al. (2020), *Edge Matching with Inequalities, Triangles,
  Unknown Shape, and Two Players*, Journal of Information Processing 28:987–1007,
  [DOI](https://doi.org/10.2197/ipsjjip.28.987),
  [author PDF](https://erikdemaine.org/papers/LessThanEdgeMatching_JIP/paper.pdf).
  Theorem 3.2 explicitly treats counting directed Hamiltonian paths with or
  without prescribed endpoints, on simple planar 3-regular directed graphs with
  indegree/outdegree at most two. The proof is parsimonious. This supplies the
  source complexity theorem; our literal H/D/A encoding supplies the transfer.

## Searches and conclusions

Queries included `HD motif statistical test permutation`, `alignment columns
permutation test motif phylogenetic`, `column permutation Hamiltonian motif`,
`motif permutation #P`, the exact thesis title and DOI, and current source
repositories for the original pipeline. Both available web search engines
were used; primary papers were opened when accessible. Related motif discovery,
alignment shuffling, and general permutation-test papers were found and credited.

No exact HD-prevalence column-order counting classification or the particular
three-state multiplicity result was found in this search. That absence is not
a novelty certificate. The recurrence is an explicit application of standard
finite automata and grouping identical choices; novelty should be assessed for
the specific problem and combined characterization, not for dynamic programming
as a general technique.

The original biological problem is only partly addressed. The package tests a
specified symmetry null, including known-ancestor strata under independent-site
models. It does not automatically infer a valid permutation group from neutrality,
an estimated alignment, or a fitted ancestor. It does not interpret all
departures from the null as positive selection for HD.

## Previously attempted candidates excluded

The audit found existing Darling anchoring and MACSE packages, and a substantive
parked MSLC hardness attempt inside the Darling research record. Those questions
were excluded, including the failed attempt. Later RNA methods already relax
substantial Sankoff restrictions; reproducing those methods was not treated as a
new result. HMMER short-sequence calibration was screened as another reserve,
but no result was developed or claimed for it in this package.
