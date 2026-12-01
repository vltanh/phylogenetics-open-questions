# Source, selection and novelty audit

Audit date: 2026-11-29 (America/Chicago). Research base: repository commit `0960bcc7`.

## Exact question and operational convention

Catalogue `kolekar2012.1` asks for an RTD extension that detects recombinants and accounts for recombination before bacterial-genome use. Primary source: Kolekar, Kale and Kulkarni-Kale (2012), *Molecular Phylogenetics and Evolution* 65, 510–522, [DOI 10.1016/j.ympev.2012.07.003](https://doi.org/10.1016/j.ympev.2012.07.003).

The author's implementation was read at commit [`1af0cf8c70b7a361435884c13d3eea2424042ea7`](https://github.com/pandurang-kolekar/rtd-phylogeny/blob/1af0cf8c70b7a361435884c13d3eea2424042ea7/src/rtd_phylogeny.py). `getRTD`, lines 18–29, applies literal `re.sub`, splits at matches, and removes the prefix/suffix entries. `getMeanSD`, lines 32–41, uses population standard deviation and sets both summaries to zero for empty return lists. Thus matches are greedy and non-overlapping, and each return excludes the matched word. The general article description does not settle every overlapping-word edge case; this pinned code is the precise semantics of the present theorem. Overlapping occurrence-start differences are a different convention and are not silently substituted.

The Lean definitions enumerate actual literal DNA substring starts, greedily select starts separated by at least the word length, and subtract the word length between consecutive accepted starts. `Windows.lean` and `Occurrences.lean` prove the run formulas' source-level bridge. Closed-form histograms are consequences, not definitions of the main observations.

## Prior repository work: an earlier screen, no duplicated proof

The root audit inspected 309 remote refs and all 286 PRs then returned by GitHub, plus repository paths, commit descriptions, and question IDs. It excluded existing work on `hu2011.1`, `allman2017-statistically.1`, `bromberg2016.2`, `chockalingam2020.1`, and `multi-spam.1`.

A subsequent full history-content search found an earlier **literature-screening mention** of `kolekar2012.1` in commit [`5505f318a5153e89bf3aa0c482ad6e4b5812e671`](https://github.com/vltanh/phylogenetics-open-questions/blob/5505f318a5153e89bf3aa0c482ad6e4b5812e671/chockalingam2020.1-indel-acs/docs/SOURCE_AUDIT.md). It records the 2016 RV-Typer recombinant experiments and says the item was not repackaged as new. This is prior screening, and is explicitly credited. No earlier mathematical draft, implementation or proof package about RTD fibres or this collision family was found. The present work develops a different theoretical result beyond that empirical partial answer.

The final root recheck refreshed origin to **421 remote refs**. Full content-history searches across origin for the selected question IDs found only historical catalogues and the disclosed RTD screening note. A fresh PR search for the selected IDs returned no existing question package. This final check supplements, rather than replaces, the initial 309-ref/286-PR audit above.

The current catalogue's unqualified `open` marker is not itself evidence of novelty. Catalogue wording/status was not edited in this one-directory change.

## Primary literature checked

1. **Kolekar et al. (2012), original RTD paper.** Establishes the method and the recombination extension request; no claim that a global RTD vector universally identifies recombination.
2. **Kolekar, Waman, Kale and Kulkarni-Kale (2016), RV-Typer.** [PLOS ONE DOI 10.1371/journal.pone.0149350](https://doi.org/10.1371/journal.pone.0149350), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC4752186/), section “Effect of recombination on RTD-based typing of Rhinoviruses.” Reference sequences were checked by RDP4. Simulated recombinants could inherit a major-parent type or yield no type; the article recommends recombination analysis for conflicting typing results. This is relevant empirical partial progress, not the theorem proved here.
3. **Afreixo et al. (2009), inter-nucleotide distances.** [DOI 10.1093/bioinformatics/btp546](https://doi.org/10.1093/bioinformatics/btp546), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC2778338/). Distinguishes ordered distance information, which can reconstruct sequence with initial positions, from distributional summaries. We do not claim that the generic loss-of-order principle is new.
4. **Author's RTD implementation (2020 commit above).** Fixes the exact greedy matching and moment conventions. It contains no breakpoint scanner or RTD-fibre characterization in the inspected revision.

Searches used both available search systems, including the exact article title and combinations of “return time distribution”, “recombination”, “recombinants”, “permutation”, “identical sequences”, “inter-nucleotide distance”, “reconstruction ambiguity”, and “sliding window”. These searches found no prior proof of the exact long-run fibre or the same-coordinate, arbitrary-word-bound single-crossover family. Absence from these searches is not an exhaustive novelty guarantee.

## Older candidates retired before selection

| Candidate | Prior result and decision |
|---|---|
| `tang2003.1`, unequal gene content | Tang, Moret, Cui and dePamphilis, *Phylogenetic reconstruction from arbitrary gene-order data* (BIBE 2004), [DOI 10.1109/BIBE.2004.1317396](https://doi.org/10.1109/BIBE.2004.1317396), extends GRAPPA to arbitrary gene content. [Author publications/PDF source](https://www.cs.unm.edu/~moret/papers.html). The practical extension was already addressed; no claim of a universally polynomial exact method is inferred. |
| `tang2003.2`, nuclear-scale inversion medians | Rajan, Xu, Lin, Swenson and Moret (2010), *Heuristics for the inversion median problem*, [DOI 10.1186/1471-2105-11-S1-S30](https://doi.org/10.1186/1471-2105-11-S1-S30), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC3009502/), reports ASM on genomes with 25,000 genes. This addresses the practical bottleneck empirically; it is not a general exact polynomial algorithm or a proved approximation guarantee. |
| `hu2011.1`, encoding analysis | Already has repository [PR #113](https://github.com/vltanh/phylogenetics-open-questions/pull/113), a DCJ marginal-rigidity classification. Excluded. |
| `hu2011.2`, insertion/loss/duplication extension | Hu, Lin and Tang (2014), *MLGO: phylogeny reconstruction and ancestral inference from gene-order data*, [DOI 10.1186/s12859-014-0354-6](https://doi.org/10.1186/s12859-014-0354-6), explicitly handles these events. Existing practical result; not recast as new. |

The resulting priority is a precise old RTD obstruction plus a reusable exact computational component. Model-based statistical detection, multiple breakpoints, donor inference, and bacterial validation remain open in this package.
