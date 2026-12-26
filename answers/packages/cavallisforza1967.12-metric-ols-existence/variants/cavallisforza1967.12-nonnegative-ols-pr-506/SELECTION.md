# Selection and prior-work audit

- Baseline main commit: 1c274921c61b55d0fc9e338b1316b51c467b7685.
- Read the complete questions.tsv blob (6,600 lines including header/trailing line); filtered for theoretical open problems without draft links (826 rows under a literal tab-column filter). Selected the 1967 question after examining earlier candidates.
- The original PDF p. 564 was read: https://matematica.unibocconi.eu/sites/default/files/media/attach/Cavalli-Sforza_et_al-1967-Evolution.pdf
- Repository default-branch code search for cavallisforza1967.12 and PR search for cavallisforza1967 returned no matches. This is not an exhaustive all-branch search. No prior package was located.
- Yule 1925.2/.3 excluded because repository mckenzie2000.1 and choi2020 selection notes document earlier screening and Reed–Hughes (2007) prior catastrophe work.
- Kruskal 1977.3/.4 excluded: repository IDENTIFIABILITY_CLASSIFICATION.md already documents the arithmetic length distinction and the literal counterexample.
- Relevant literature: https://doi.org/10.1002/net.22090 (Hosseini–Wormald, 2022, §2.3, §3.2), https://doi.org/10.1093/sysbio/46.1.101 (Felsenstein, 1997). The first proves the pendant formula and an NNI sign property, not the universal refinement statement in the inspected text. The novelty assessment remains bounded.
- The global refinement theorem and counterexamples also appear in the canonical residual-block package. This variant retains its independently written proofs. [PR #492 package](../cavallisforza1967.12-nonnegative-ols/README.md).
