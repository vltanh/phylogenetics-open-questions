# Source and prior work

- Kim and Sinha (2007), §§2.2 and 3.2, Fig. 1C,
  Eqs. (2) and (7), pp. 291 and 294. Fig. 1C visits
  an insertion call and a deletion-or-alignment
  call per used parent position, with an additional
  terminal insertion call. The two probabilities are
  set proportional to branch length. Eq. (7) uses
  event counts inferred on the two closest sibling
  branches. Their suggested nonlinear generalization
  concerns those Bernoulli probabilities. The draft
  changes them at the same eligible decisions and
  conditions on fixed branch lengths.
  [Indelign](https://doi.org/10.1093/bioinformatics/btl578)
- Thorne, Kishino and Felsenstein (1991), pp. 116–119,
  derive TKF91 finite-time transition probabilities
  by conditioning on original link survival or
  deletion. Their expressions include survival
  (e^{-\mu t}) and a linked insertion-length
  factor (\lambda\beta(t)). Holmes (2005), §§3–4,
  estimates rates with expected event counts and
  time-integrated sequence lengths. Those
  sufficient statistics differ from counts of
  visited Indelign widgets.
  [TKF91](https://doi.org/10.1007/BF02193625)
  [Evolutionary EM](https://doi.org/10.1093/bioinformatics/bti177)
- Rivas and Eddy (2015), Figs. 2–4 and Table 1,
  parameterize evolutionary alignment models with
  time-dependent gap opening and extension.
  De Maio (2021), Eqs. (3)–(6) and Fig. 5,
  derives cumulative gap lengths and constructs an
  approximate finite-time pair HMM under a
  different model. The exact unit-birth restriction
  of the one-directional widget is consistent
  with the underlying birth process.
  [Evolutionary gap models](https://doi.org/10.1186/s12859-015-0832-5)
  [Cumulative indel model](https://doi.org/10.1093/sysbio/syaa050)
- Ezawa (2016), local likelihood computations and
  the comparison of short-time alignment
  probabilities with Kim and Sinha's HMM, distinguishes
  finite chronological histories from HMM gap
  probabilities. The present fixed-length obstruction
  tests subdivision of the whole insertion kernel.
  [Local alignment probability](https://doi.org/10.1186/s12859-016-1167-6)
- Kim and Sinha (2010), “Modification of Indelign,”
  p. 11 of the PDF, partition large sets of dependent
  blocks to reduce annotation cost. The reported
  modification concerns the search of annotations.
  [Indelign follow-up](https://doi.org/10.1186/1471-2105-11-54)
- Prentice and Gloeckler (1978) derive the proportional
  grouped-hazard likelihood. In this package the
  complementary log-log form is applied to annotated
  Indelign decisions with a branch length offset.
  [Grouped survival likelihood](https://pubmed.ncbi.nlm.nih.gov/630037/)

Repository and all-state PR queries covered the exact ID,
Indelign probabilities, nonlinear branches and time-specific
indel rates. PR #1562 concerns exact annotation when there
are repeated events under a separate continuous-time model.
The `kim2007.5` package concerns nonlocal realignment at
fixed parameters. This package fits branch probabilities
in the original Bernoulli widget and studies its scope
under branch subdivision.
[PR #1562](https://github.com/vltanh/phylogenetics-open-questions/pull/1562)
