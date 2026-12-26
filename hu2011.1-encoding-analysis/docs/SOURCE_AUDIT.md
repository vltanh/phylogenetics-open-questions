# Source audit and research boundary

Checked on 2026-11-29. The selected row is `hu2011.1` in `questions.tsv`, family
“Alignment-free tree inference”, marked theoretical and open in the catalogue.
The row asks for mathematical and statistical analysis of MLBE, MLBE2, and MLME.

## Primary literature

1. **Hu, Gao, Zhang, Tang (2011)**,
   [Maximum likelihood phylogenetic reconstruction using gene order encodings](https://doi.org/10.1109/CIBCB.2011.5948459).
   This is the original catalogue source. Its bibliographic entry and abstract
   were located, but the complete IEEE paper could not be retrieved during this
   run. The exact model scope of the original experiments is therefore not
   treated as a new premise. The package states a self-contained DCJ model and
   calls its relation to the broad question partial.
2. **Lin, Hu, Tang, Moret (2013)**,
   [Maximum likelihood phylogenetic reconstruction from high-resolution whole-genome data and a tree of 68 eukaryotes](https://pmc.ncbi.nlm.nih.gov/articles/PMC3712796/).
   Sections 2.1–2.3 introduce adjacency/content encoding, give approximate
   uniform-DCJ transition rates, and set the binary equilibrium frequencies.
   It is direct prior work on this modelling question and is credited in the
   manuscript. It does not state the arbitrary-generator converse proved here.
3. **Hu, Lin, Tang (2014)**,
   [MLGO](https://doi.org/10.1186/s12859-014-0354-6).
   Develops the practical likelihood and ancestral-inference framework with
   gene insertion, deletion, and duplication. Thus the simple extension asked
   in `hu2011.2` is not selected as new work.
4. **Biller, Guéguen, Tannier (2015)**,
   [Moments of genome evolution by Double Cut-and-Join](https://doi.org/10.1186/1471-2105-16-S14-S7).
   Theorem 1 and its proof give the exact single-adjacency recurrence and
   breakpoint expectation for a uniform perfect-matching DCJ chain. Its
   “A link with sequence evolution” section discusses the relation to binary
   encodings and simultaneous character changes. This excludes a claim that
   those one-bit formulas or the dependence observation are new here.
5. **Zhou, Lin, Feng, Zhao, Tang (2017)**,
   [Phylogeny analysis from gene-order data with massive duplications](https://doi.org/10.1186/s12864-017-4129-0).
   Introduces multiplicity encodings and transition models, reinforcing the
   exclusion of a basic duplication-extension target.
6. **Kemeny and Snell (1960)**, *Finite Markov Chains*.
   Standard finite-state strong lumpability is background. The formalization
   defines the property by the generator equality criterion, and does not
   claim to formalize continuous-time stochastic process construction.

## Search and duplicate check

The fresh main checkout contains no `hu2011` result directory. A GitHub PR
search for `hu2011` across all PR states returned no results. Targeted searches
combined “DCJ”, “lumpability”, “gene adjacency”, “Markov”, “uniform”, and
“gene order encodings”. They found the above prior work, but not the converse
classification for arbitrary state-dependent DCJ rates. Absence from this
search is not a proof of novelty.

## Result and exclusions

The main result covers the entire full-state-space DCJ generator class for any
even number of extremities at least six. It permits zero and asymmetric rates;
the exact Markov-marginal condition forces uniformity. The condition uses all
possible adjacency characters and all initial genome distributions. At four
extremities it permits exactly arbitrary target-dependent rates.

The initial possible route was to derive exact uniform adjacency rates and use
them as a distance correction. The 2015 paper already contains that result,
so that route was dropped. A second explored route constructs exact Markov
chains on partial matchings of a fixed endpoint set; it is recorded as future
work because this package does not include its complete Lean bridge. The
current proof does not assert that a misspecified composite likelihood is
inconsistent, nor that a valid collection of marginals is independent.

No original source author was contacted. No result is attributed to their
endorsement. The broad catalogue question remains partially open.
