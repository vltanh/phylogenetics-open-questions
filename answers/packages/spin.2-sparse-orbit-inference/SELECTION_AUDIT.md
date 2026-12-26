# Selection and overlap audit: spectral and algebraic reconstruction

Audit date: 2026-11-29 (America/Chicago). Catalogue base:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

The exact catalogue family contains 36 rows, including 17 theoretical questions.
The audit inspected the current repository tree, available repository history,
remote branch names, and the titles, descriptions and branch names of all 286
pull requests returned by the all-state API snapshot (PRs 1–286). Exact question
IDs and broader terms such as SBD, stable base, orbit, almost-split, Walsh,
parameter recovery, spectral, and invariants were searched. This is a documented
search, not a guarantee that no equivalent result exists anywhere.

## Priority decisions

| Priority | Question | Decision and reason |
| --- | --- | --- |
| 1 | `spin.3` (2012) | Develop a complete linear-span characterization for the stable-base-distribution component. No earlier repository attempt was found. ATR and covarion remain outside this package. |
| 2 | `spin.2` (2012) | Develop sparse orbit-based inference for any taxon count, with finite exact calibration and a concrete information-loss obstruction for taxon subsampling. Classical randomization and multinomial evidence methods are credited. |
| Literature record | `casanellas2007.4` (2007) | The general request to use invariants for parameter recovery already has published answers. Supply a clearly attributed constructive proof package for positive binary split spectra and a four-state edge inverse; do not present established inversion as a discovery. |

The oldest attractive questions were screened first. The 2012 questions received
new research effort only after the older easy routes were found to be covered by
published work or not to have a clear new algorithmic advance.

## Other theoretical rows

| Question(s) | Audit outcome and remaining scope |
| --- | --- |
| `jaffe2020.1` | Excluded: repository PR [191](https://github.com/vltanh/phylogenetics-open-questions/pull/191) already studies exact containment of the NJ and SNJ guarantee regions. |
| `rius2005.1`, `casanellas2007.2` | Broad arbitrary-taxon invariant reconstruction has published solutions: Allman–Rhodes (2004) and Casanellas–Fernández-Sánchez (2011). No new reconstruction claim is made. |
| `rius2005.3` | Duplicates the parameter-recovery direction of `casanellas2007.4`; not given a redundant second directory. |
| `eriksson2005.1` | Parked after literature correction. The printed rank theorem used in the question was corrected in later work; rank/parsimony identities and subflattening construction are established. A demonstrably improved algorithm exploiting near-splits remains a separate task. |
| `spin.1`, `spin.4` | Deferred. Published exact mimicking results prevent an unrestricted universal discriminator; identifiable subclasses and statistically useful model selection require additional hypotheses. No full classification is claimed. |
| `holland2013.2` | Parked. Weighted quartet placement and split weighting have substantial prior work; merely propagating a bottleneck score or adding weights after closure would not justify a new result. A new weight-sensitive split-generation method remains open here. |
| `barton2022.3`, `barton2022.6` | Deferred after priority screening. Optimal invariant selection and higher-level distinguishing families remain substantial tasks; no solution is claimed. |
| `barton2022.9` | The requested quarnet-assembly software direction has a published implementation, Squirrel (2025), with a consistency theorem for full triangle-free level-1 data. Exact maximum displayed-quarnet optimization is a distinct remaining question. |
| `wu2024.1`, `wu2024.2` | Deferred. Larger-cycle CF invariant generation and the particular eight-taxon merging interface were not resolved by this batch. |
| `wu2024.3` | Later level-1 parameter identifiability results include both recoverable quantities and explicit exceptions. Any inversion implementation must respect those exceptions. No duplicate all-parameter recovery claim is made. |

## Nearby repository work, distinguished from these questions

- PR [227](https://github.com/vltanh/phylogenetics-open-questions/pull/227)
  concerns equivariant mixture spans for Young and Johnson actions, not the SBD
  model. PR [27](https://github.com/vltanh/phylogenetics-open-questions/pull/27)
  includes equal-input mixture spans at a particular taxon/state boundary. Neither
  is used as a proved premise or relabeled as the present SBD result.
- PR [131](https://github.com/vltanh/phylogenetics-open-questions/pull/131)
  concerns sequential evidence for a specific CFN quartet experiment. It does not
  implement or settle SPIn's large-taxon orbit-symmetry inference question.
- PR [101](https://github.com/vltanh/phylogenetics-open-questions/pull/101)
  concerns canonical-invariant algebraic independence, not constructive
  recovery of split parameters. Walsh algebra is shared classical background.

## Principal primary sources

1. Kedzierska, Drton, Guigó and Casanellas (2012),
   [SPIn: Model Selection for Phylogenetic Mixtures via Linear Invariants](https://doi.org/10.1093/molbev/msr259).
2. Allman and Rhodes (2004),
   [Quartets and parameter recovery for the general Markov model of sequence mutation](https://doi.org/10.1155/S1687120004020283).
3. Casanellas and Fernández-Sánchez (2011),
   [Relevant phylogenetic invariants of evolutionary models](https://doi.org/10.1016/j.matpur.2010.11.002).
4. Matsen (2009),
   [Fourier transform inequalities for phylogenetic trees](https://doi.org/10.1109/TCBB.2008.68).
5. Casanellas, Fernández-Sánchez and Kedzierska (2012),
   [The space of phylogenetic mixtures for equivariant models](https://doi.org/10.1186/1748-7188-7-33).
   Its main span theorem treats five specified equivariant models. Linear or
   signed affine span must be distinguished from the convex stochastic mixture set.
6. Allman and Rhodes (2006),
   [Phylogenetic invariants for stationary base composition](https://arxiv.org/abs/q-bio/0407035).
7. Casanellas, Homs and Torres (2024),
   [A novel algebraic approach to time-reversible evolutionary models](https://doi.org/10.1137/23M1605302).
8. Snyman, Fox and Bryant (2023), [flattening rank correction](https://doi.org/10.1007/s00285-023-01875-y).
9. Matsen and Steel (2007),
   [Phylogenetic mixtures on a single tree can mimic a tree of another topology](https://doi.org/10.1080/10635150701627304).
10. [Squirrel (2025)](https://doi.org/10.1093/molbev/msaf067).
11. Allman, Baños, Garrote-Lopez and Rhodes (2024),
    [Identifiability of level-1 species networks from gene tree quartets](https://doi.org/10.1007/s11538-024-01339-4).

Each question package adds its own exact theorem scope, source notes, verification
record and remaining work. Source-reviewed Lean drafts are not described as
externally accepted; the integration build, actual axiom audits and both kernels now pass, while external submission remains pending.


Integration verification on 1 December 2026: The pinned full build, all 31 original target axiom audits and both Lean and NanoDa Comparator kernels pass. The complete audit in `lean/scripts/FullAudit.lean` covers 512 library and independent Solution declarations, finding only `propext`, `Quot.sound` and `Classical.choice`. The source question remains Claimed, since this complete answer is unpublished.
