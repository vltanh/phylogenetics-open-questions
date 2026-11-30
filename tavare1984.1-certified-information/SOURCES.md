# Literature and repository audit

Audit performed November 29, 2026 (America/Chicago). This is a targeted novelty search, not a claim of exhaustive coverage.

## Original problem and published partial answers

1. **S. Tavaré (1984), pp. 152–153, Section 9.1.** [DOI](https://doi.org/10.1016/0040-5809(84)90027-3); [author-hosted full paper](https://www.columbia.edu/cu/simontavare/STpapers-pdf/T84a.pdf). The question concerns extra information about theta in joint allele and segregating-site counts. The preceding development gives a geometric-stage representation for mutation counts. The original text was inspected.
2. **R. C. Griffiths (1982).** [DOI](https://doi.org/10.2307/1426518); [publisher abstract](https://www.cambridge.org/core/journals/advances-in-applied-probability/article/number-of-alleles-and-segregating-sites-in-a-sample-from-the-infinitealleles-model/E531AC4D9D5C03A9F828E17EB544DAE1). Establishes the joint law, cited by the original question. Abstract and bibliographic record were inspected; full text was not available in this audit. No novel joint-law claim is made.
3. **R. C. Griffiths and S. Tavaré (1996), equation (9), discussion of constant population size, and Table 2.** [DOI](https://doi.org/10.1016/0895-7177(96)00046-5); [author-hosted manuscript](https://www.columbia.edu/cu/simontavare/STpapers-pdf/GT96.pdf). Full manuscript inspected. It gives the joint-count recurrence and numerical likelihood/information comparisons. Table 2 reports observed information. This is a substantial **published partial answer**, explicitly stated in the PR description. The present work uses its constant-population recurrence and adds a finite certificate for expected-information sums; it does not claim the recurrence or data-processing inequality as new.
4. **H. Innan et al. (2005).** [DOI](https://doi.org/10.1534/genetics.104.032219); [PubMed](https://pubmed.ncbi.nlm.nih.gov/15654103/). Abstract inspected. Studies haplotype-frequency distributions and segregating-site counts, including exact calculations and testing. Richer configurations are relevant prior work; no claim to have read every proof in this paper.
5. **R. C. Griffiths and S. Tavaré (2018).** [DOI](https://doi.org/10.1016/j.tpb.2018.04.006); [author-hosted full paper](https://www.columbia.edu/cu/simontavare/STpapers-pdf/GT18.pdf). Full paper inspected. Develops ancestral inference using haplotypes and mutations, including sampling methods and variable population sizes. It does not itself establish the specific explicit expected-information truncation bound claimed here.
6. **A. RoyChoudhury and J. Wakeley (2010).** [DOI](https://doi.org/10.1016/j.tpb.2010.05.003); [author-hosted full paper](https://wakeleylab.oeb.harvard.edu/sites/g/files/omnuum5776/files/wakeleylab/files/roychoudhuryandwakeley2010.pdf). Full text inspected. Its sufficiency result uses free recombination/independent sites in the relevant limit. This is not the no-recombination experiment treated here.
7. **S. E. Ramos-Onsins et al.** [DOI](https://doi.org/10.1017/S0016672307008877). Publisher text inspected on inference with a fixed number of segregating sites. Fixing a simulator's site count and conditioning the original law are distinct operations. Our recurrence always uses the original joint law.
8. **Y.-X. Fu and W.-H. Li (1993).** [DOI](https://doi.org/10.1093/genetics/134.4.1261); [primary abstract](https://pmc.ncbi.nlm.nih.gov/articles/PMC1205593/). The parent task inspected the abstract, which discusses ideal-information variance bounds and asymptotic optimality of Watterson's estimator. It does not state a joint-count truncation certificate. Full PDF was not inspected in this audit.

Searches included the original titles and author follow-ups, and combinations of `alleles`, `haplotype counts`, `segregating sites`, `Fisher information`, `expected information`, `exact`, `bound`, and `truncation`. No matching explicit tail certificate or identical three-sample lower-bound expression was found. This negative search result is provisional and does not establish priority.

## Repository exclusion search

The parent research task audited the updated main branch at `0960bcc7ac47dc7e28b8be676aaefecac5665507`, all fetched branches/history (308 fetched remote refs), question-directory names, and all-state pull-request searches. This subtask also ran exact all-state PR searches for `tavare1984` and `ewens1972`; both returned no matching prior PR. The broader history audit nevertheless found that `ewens1972.1` had already been screened in `research/statistics-random-20261129:mckenzie2000.1-cherry-uncertainty/SOURCES.md`; it was excluded. No earlier attempted solution of `tavare1984.1` was found before the present checkpoint branch.

Repository: <https://github.com/vltanh/phylogenetics-open-questions>.
Current working branch: <https://github.com/vltanh/phylogenetics-open-questions/tree/research/random-tavare1984-1-info-20261129/tavare1984.1-certified-information>.

## Selection rationale

The question dates to 1984 and asks for useful information comparisons. Reusing the established finite law made an exact, certified algorithm attainable. The previously screened `ewens1972.1` was excluded; other Ewens candidates were not selected because substantial classical work already handles their core calculations or their identifiability scope was less clear. The present Tavaré question was selected only after excluding prior repository attempts and identifying a bounded contribution beyond the known recurrence and numerical comparisons.

## Scope of credit

The coalescent interpretation, the published joint-count recurrence, and the Ewens-law allele information are background. The finite generating-moment bounds, geometric certificate for the expected-information difference, rational computation with a stopping rule, and the explicit three-sample witness are the claims of this draft. The event-history and geometric-convolution checks independently test the implementation. Lean source review is recorded honestly as uncompiled; no specialist or source-author endorsement is claimed.
