# Research record

## Selected question and priority

`snaq.7` (2016), theoretical, Quartet and quintet inference:
Develop theory comparing network pseudolikelihoods to select the number of
hybridizations, potentially using partial independence between quartets.
Source: [Solís-Lemus–Ané](https://doi.org/10.1371/journal.pgen.1005896), Discussion,
“Uncertainty in the number of hybridizations.”

This is an older unresolved theory direction with a concrete statistical
obstruction. The package does not claim to solve model selection or to introduce
the generic weighted Cauchy–Schwarz bound.

## Exclusions before selection

- `nanuq.5`: excluded as already addressed by the cut-model test and its singular
  distribution in [TINNiK (2024)](https://doi.org/10.1186/s13015-024-00266-2),
  implemented in MSCquartets and used in NANUQ+.
- `snaq.8`: excluded because [Cai–Ané (2021)](https://doi.org/10.1093/bioinformatics/btaa863)
  supplies the network goodness-of-fit framework and QuartetNetworkGoodnessFit.
- `nanuq.3`: excluded as previously worked in repository PR #59; that package
  develops arbitrary-dependence betting evidence and a one-locus obstruction.
  It does not contain this finite-positive MSC, arbitrary-m weighted extremum.
- Other previously attempted tracks were excluded by the coordinating review:
  Yang threshold calibration, QS-Net computation, NANUQ error regions and
  minimality, Baños reconstruction, and SNaQ placement optimization.

## Source and prior-art check

Read the original SNaQ Discussion directly. Its independence condition has two
parts: at most one shared taxon **and no shared internal edges**. Retaining the
second condition is essential; the result is not a counterexample to that claim.

Primary follow-up sources checked:

- Cai–Ané (2021), candidate-network goodness of fit and correlation correction.
- [Allman–Mitchell–Rhodes (2022)](https://doi.org/10.1093/sysbio/syab008),
  single-quartet tests and dependence in multiple testing.
- [Lanfear–Hahn (2024)](https://doi.org/10.1093/molbev/msae214), discussion of
  nonindependence among quartet concordance factors.
- Kingman holding-time theory and its standard finite exponential representation;
  the telescoping moment is a consequence of those classical rates.

Searches for disjoint-quartet covariance, quartet effective sample size, and
MSC variance inflation did not locate this sharp arbitrary-m extremum or the
uniform four-stem construction. This bounded search is not proof of novelty.
Published eight-taxon or general coalescent covariance work may contain related
calculations; specialist review is still needed.

## Result and limits

Proved on paper: sharp weighted variance-inflation supremum, strict
non-attainment, arbitrary positive quartet CF, arbitrary m, finite positive
binary ultrametric realizations, and explicit stem budget independent of m.
The same argument applies to centered log-score contrasts.

Formalized in source: all numbered finite claims, including the complete
four-stem finite-mixture bound. The actual MSC process and its standard
probabilistic interpretation remain a paper-to-model bridge, explicitly
disclosed in all status documents.

Remaining: a general exact independence characterization; lower inflation
bounds under structural edge separation; calibrated topology-aware composite
likelihood model selection; and complete formalization of the continuous-time
coalescent construction. No new network-selection test is claimed.
