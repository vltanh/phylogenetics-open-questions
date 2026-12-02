# `yang1995.1` — Testing for excess convergent substitutions

Yang, Kumar and Nei discuss identical changes inferred on the cow and langur lysozyme branches and ask whether they occur more frequently than expected under the same substitution pattern throughout the tree. They cite Goldman's phylogeny-based DNA model diagnostics as a starting point. The question asks for a significance test, so either outcome on the lysozyme alignment can answer it. [Yang, Kumar and Nei (1995), Discussion, p. 1648](https://academic.oup.com/genetics/article-pdf/141/4/1641/35434407/genetics1641.pdf#page=8), [Goldman (1993)](https://doi.org/10.1007/BF00182751)

## The published test

Zhang and Kumar preselect directed lineages on a phylogeny. The lineages may share a starting node and otherwise have disjoint paths. A lineage's change is defined by its endpoint states. For ancestral amino acids $a,b$ and descendants $c,d$, in both cases $c=d$, $a\ne c$ and $b\ne d$. They call the change parallel if $a=b$ and convergent if $a\ne b$. This terminology separates the two kinds of changes that the 1995 discussion groups together. [Zhang and Kumar (1997), Methods, pp. 528–529 and Fig. 1](https://doi.org/10.1093/oxfordjournals.molbev.a025789)

Equations (1)–(3) sum the probabilities of the appropriate amino acid configurations on the tree, using transition probabilities from a common model and the length of each branch. If $m$ sites are independent and identically distributed and the null parameters are fixed, the number of true event sites follows $\operatorname{Binomial}(m,p)$, where $p$ is the calculated probability for the relevant event type. Equation (4) gives the upper tail for an observed count, and Eq. (5) gives a Poisson approximation for rare events. The historical application estimates branch lengths and uses inferred ancestral states to count events. The binomial calculation therefore describes the complete-state null, with the reported tests applying it to a reconstructed count. [Zhang and Kumar (1997), Methods, pp. 528–530, Eqs. (1)–(5)](https://doi.org/10.1093/oxfordjournals.molbev.a025789)

## The cow and langur example

Table 1 reports four inferred parallel-change sites, numbered 14, 21, 75 and 87 in the human lysozyme reference sequence. The expected numbers are 0.110, 0.299 and 0.374 under the equal-input, JTT-f and data-specific models, respectively. Each model gives reported $p<0.001$. The same comparison infers zero convergent-change sites under the paper's different-ancestor definition, with upper-tail probability one. When both sites 75 and 87 are removed, the paper's pairwise tests no longer reject at the 1% level. These are protein-wide count tests. [Zhang and Kumar (1997), Fig. 5, Table 1 and Discussion, pp. 532–534](https://doi.org/10.1093/oxfordjournals.molbev.a025789)

## Sensitivity to the null model

Branch homogeneity can coexist with different equilibrium amino acid frequencies at different sites. In a later fly comparison, Zou and Zhang infer 292 convergent sites on two specified terminal branches. Their Table 1 gives an expectation of 194.2 with protein-wide frequencies and 475.2 with site-specific frequencies on the same set of sites. This illustrates how the same observed count can change from an excess to a deficit while a site's substitution pattern is still shared across branches. Their CAT analysis uses a subset of the proteins. [Zou and Zhang (2015), Results and Table 1](https://doi.org/10.1093/molbev/msv091)

The cited authors developed the tests and carried out the analyses. OpenAI Codex checked their scope against the original question and curated the catalogue record.
