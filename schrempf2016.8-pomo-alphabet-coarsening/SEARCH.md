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
| [Malekpour, Kalirad and Majidian 2025](https://doi.org/10.1093/gbe/evaf050) | PoMoCNV application to copy-number evolution | Existing application to a different type of state; not called a new construction here |
| [ESEB 2025 abstract book](https://eseb2025.com/docs/eseb2025-abstract-book.pdf) and [Borges lab project description](https://www.vetmeduni.ac.at/en/population-genetics/research/borges-lab/team) | PoMo-cod programme/abstract | Evidence of active related work; not treated as a complete published theorem or software validation |
| [Görnerup and Nilsson Jacobi 2010](https://doi.org/10.1186/1471-2105-11-201) | Aggregation of codon substitution chains | Credits existing codon lumping work |
| [Davydov, Robinson-Rechavi and Salamin 2017](https://doi.org/10.1093/bioinformatics/btw632) | State aggregation for likelihood computations; exact Markov condition versus practical heuristic | Credits existing state-aggregation framework |

The 2019 model section explicitly introduces `K` alleles. Section 2 of the 2022 paper again defines a population of `N` individuals and `K` alleles and gives the boundary rate `N μ_ab`. Thus an arbitrary-K stationary distribution or generator alone is not a novel answer.

No inspected source states the exact supported-state criterion proved here: base mutation lumpability together with closure of every coarse block that contains an internal supported edge. The standard Markov row-sum criterion is not claimed as new. The novelty claim is limited to its specialization and the resulting failure of lifting lumpability through boundary-mutation PoMo. Search absence is not proof of novelty; a reviewer should check this precise specialization before publication.

## What remains open

The original practical extension to mature amino-acid/codon phylogenetic inference is broader than this note. This package does not claim to supersede ongoing PoMo-cod work. It establishes an obstruction to one exact state-reduction route, provides the positive iff characterization, and supplies an exact sparse prototype. Selection-dependent interior dynamics and quantitative approximate reductions are natural next directions.
