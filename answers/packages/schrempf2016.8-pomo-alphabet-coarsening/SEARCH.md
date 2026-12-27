# Prior-work audit and novelty boundary

Audit date: 2026-11-29 (America/Chicago). Repository baseline: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Repository audit

A separate audit agent retrieved all-state PRs through GitHub API pages 1–3 (`per_page=100`, counts 100, 100, 86; PRs 1–286) and branches through pages 1–4 (counts 100, 100, 100, 7; 307 branches). The local 308 remote refs include HEAD. Root directory names, all-ref commit messages, and source mentions were searched across these refs. The exact ID `schrempf2016.8` had no prior question directory, PR title/body match, or source mention outside the catalogue TSV files. This was a snapshot audit; concurrent later work is possible.

The initial candidate `smrt.1` was excluded after the audit found PR #68. Related `smrt.2` and `smrt.3` were also excluded (PRs #58 and #247). No work on those questions is included here.

Representative local searches:

```sh
rg -n 'schrempf2016\.8|revPoMo|PoMo|lumpab|coarsen' . --glob '*.md' --glob '*.tex' --glob '*.tsv'
git log --all --oneline --grep='schrempf\|PoMo\|lumpab'
```

## Literature searches

Primary sources were checked using both web search engines. Queries included:

- `reversible polymorphism aware phylogenetic models amino acid codon arbitrary alphabet 2016 Schrempf`
- `PoMo codon amino acid polymorphism-aware model alphabet reversible stationary distribution`
- `"PoMo" "codon" model polymorphism aware 2024 2025`
- `"revPoMo" "amino acids"`
- `"polymorphism-aware" "arbitrary" alphabet`
- `PoMo lumpability codon amino acid synonymous polymorphism Markov aggregation`
- `polymorphism aware model lumpability state aggregation boundary mutation`
- `boundary mutation Moran model lumping alleles reversible codon`

| Primary source | What it establishes | Treatment here |
|---|---|---|
| [Schrempf et al. 2016](https://doi.org/10.1016/j.jtbi.2016.07.042) | Original revPoMo; explicitly suggests amino-acid/codon alphabets | Source question and model background |
| [Borges, Szöllősi and Kosiol 2019](https://doi.org/10.1534/genetics.119.302074), model section | Explicit population with `K` alleles and boundary mutations | Credits the arbitrary-alphabet mathematical construction as existing |
| [Borges et al. 2022](https://doi.org/10.1111/2041-210X.13980), Section 2 | General `K`-allele state space; fixed-state rate `N μ_ab`; RevBayes implementation | Confirms the general construction and time convention |
| [Official RevBayes PoMo tutorial](https://revbayes.github.io/tutorials/pomos/), last modified 2024-10-12 | Documents `fnPoMoKN` for any number of alleles, a reversible mutation-rate constructor, and `dnPhyloCTMC` likelihood integration | Confirms documented generic implementation on the explicitly named development branch `dev_PoMo_SNP`; no stable-release or benchmark claim |
| [Malekpour, Kalirad and Majidian 2025](https://doi.org/10.1093/gbe/evaf050) | PoMoCNV application to copy-number evolution | Existing application to a different type of state; not called a new construction here |
| [ESEB 2025 abstract book](https://eseb.org/wp-content/uploads/2025/09/eseb2025-abstract-book.pdf), p. 1066, Kotari, Kosiol and Borges, and [Borges lab project description](https://www.vetmeduni.ac.at/en/population-genetics/research/borges-lab/team) | PoMo-cod programme/abstract, including mutation bias, gene conversion, and synonymous/diversifying selection | Evidence of specialized codon research; not treated as a full journal article or software validation |
| [Görnerup and Nilsson Jacobi 2010](https://doi.org/10.1186/1471-2105-11-201) | Aggregation of codon substitution chains | Credits existing codon lumping work |
| [Davydov, Robinson-Rechavi and Salamin 2017](https://doi.org/10.1093/bioinformatics/btw632) | State aggregation for likelihood computations; exact Markov condition versus practical heuristic | Credits existing state-aggregation framework |

The 2019 model section explicitly introduces `K` alleles. Section 2 of the 2022 paper again defines a population of `N` individuals and `K` alleles and gives the boundary rate `N μ_ab`. Thus an arbitrary-K stationary distribution or generator alone is not a novel answer.

## Literature resolution of the catalog question

Follow-up audit: 2026-11-30 UTC. The question asks to apply the revPoMo construction to other alphabets such as amino acids and codons. The published arbitrary-`K` construction resolves this theoretical request: use 20 amino-acid labels or the 61 sense codons of the standard genetic code, supply reversible rates `q_ab = ρ_ab π_b`, and set allele fitnesses to one for the neutral model. The complete-pair state counts are respectively `20 + 190(N−1)` and `61 + 1830(N−1)`. Restricting to supported pairs handles zero mutation rates. These specializations are credited to the existing general construction and are not claimed as new theorems.

The official tutorial explicitly says that `fnPoMoKN` permits any allele count and supplies the likelihood call `dnPhyloCTMC`. Its worked example uses four nucleotides; its generic interface and source do not require `K = 4`. The tutorial names a development branch. We independently inspected these files at branch commit `6a4f9f75c2625d19ff0b659d96568455814062f6` (commit dated 2025-12-12):

- [RateMatrix_PoMoKN.cpp](https://github.com/revbayes/revbayes/blob/6a4f9f75c2625d19ff0b659d96568455814062f6/src/core/datatypes/phylogenetics/ratematrix/RateMatrix_PoMoKN.cpp): loops over arbitrary allele pairs, constructs boundary and Moran rates, and computes transition probabilities by matrix exponentiation.
- [Func_PoMoKN.cpp](https://github.com/revbayes/revbayes/blob/6a4f9f75c2625d19ff0b659d96568455814062f6/src/revlanguage/functions/phylogenetics/ratematrix/Func_PoMoKN.cpp): accepts arbitrary `K`, checks `K(K−1)` mutation rates and `K` fitness values, and exposes `fnPoMoKN`.
- [RateMatrix_revPoMoKN.cpp](https://github.com/revbayes/revbayes/blob/6a4f9f75c2625d19ff0b659d96568455814062f6/src/core/datatypes/phylogenetics/ratematrix/RateMatrix_revPoMoKN.cpp): implements arbitrary-`K` reversible rates and explicit stationary weights with normalization.

This is a source inspection, not an execution or performance validation. It establishes that a generic implementation exists; it does not establish stable-release support or a tested biological workflow for either larger alphabet. The PoMo-cod abstract reports simulations and focuses on disentangling selection from other forces. Such specialized modelling is broader than the catalog's theoretical alphabet-extension request.

Additional searches used both engines, including `"PoMo-cod"`, `"PoMocod" phylogenetic model`, `"polymorphism-aware" "amino acid"`, `site:revbayes.github.io fnPoMo number alleles codon`, and direct inspection of the public RevBayes branch tree. No separate full PoMo-cod journal article or public dedicated code repository was identified in this search. That absence is not needed for the literature-resolution conclusion.

No inspected source states the exact supported-state criterion proved here: base mutation lumpability together with closure of every coarse block that contains an internal supported edge. The standard Markov row-sum criterion is not claimed as new. The novelty claim is limited to its specialization and the resulting failure of lifting lumpability through boundary-mutation PoMo. Search absence is not proof of novelty; a reviewer should check this precise specialization before publication.

## Scope of the separate contribution

The original theoretical construction request is resolved in the literature. The independent coarsening characterization in this package is **Claimed**, subject to mathematical review and Lean elaboration. It establishes an obstruction to one exact state-reduction route, provides the positive iff characterization, and supplies an exact sparse prototype. Selection-dependent interior dynamics and quantitative approximate reductions are natural next directions. This work does not claim to supersede specialized PoMo-cod modelling or to validate a production amino-acid/codon inference workflow.
