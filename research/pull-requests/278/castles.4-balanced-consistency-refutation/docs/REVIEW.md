# Screening and review record

**Question status: Claimed (solved).** Original CASTLES consistency is refuted;
this is a strengthened rigorous result building on previously recognized bias.

## Prior-work screen

The 253-PR catalogue screen had no `castles.4` match. The coordinating agent's
subsequent 257-PR refresh also found no overlap. PR144 concerns `castles.5` and
is explicitly credited. No previous package or global catalogue was modified.

Primary sources inspected:

- Tabatabaee et al. (2023), DOI `10.1093/bioinformatics/btad221`;
  full primary XML from Europe PMC, original author code and its 2023 history.
  The conclusion poses the consistency question. The method text describes
  negative-tip replacement; the pinned quartet script directly assigns raw tips.
- Tabatabaee et al. (2025), DOI `10.1093/gbe/evaf200`, CASTLES-Pro;
  full primary XML and complete supplementary PDF. The methods explicitly
  identify Taylor underestimation and explain its cancellation with gene-tree
  error. Supplementary Section S2 explains terminal-formula changes; Figure S4
  compares Lambert inversion with Taylor. These observations are prior work,
  not claimed discoveries. No all-positive balanced correctness-locus theorem
  or directional rate-threshold classification was found.
- Arasti et al. (2026), DOI `10.1093/sysbio/syag025`;
  primary OUP methods/results CASTLES passages and full Discussion. This work
  develops TCMM and empirical combinations with CASTLES-Pro, including HGT and
  outlier handling. No overlapping original-CASTLES consistency theorem was found.
- Companion `castles.5-balanced-moment-fibres`, PR144;
  full paper and proof source read. Equal population means alone do not justify
  a universal claim about arbitrary empirical-summary statistics. The current
  proof instead follows the actual formula through its sample limit.

This is a scoped primary-source and repository screen, not a claim of an
exhaustive survey of every unpublished manuscript.

## Independent coordinating-agent review

The coordinating agent independently checked:

- The exact terminal population biases and the weighted elimination forcing
  equal ancestral rates if all five outputs are correct.
- The homogeneous factorization and strict exponential inequality that contradict
  internal correctness.
- Positivity of the directional quadratic's leading-deficit coefficient and the
  unique positive sign-switch threshold.
- Both exact witnesses, the strong-law application, and the pinned
  `IndepFun.comp`, `IdentDistrib.comp`, and in-probability subsequence APIs.
- The complete manuscript and principal theorem-to-source correspondence.

Review corrections included explicit constants in the Tendsto construction;
the Boolean count-complement identity and exact sample-code arithmetic;
the eventual regular-domain conditions including nonzero `d_est`; careful raw
versus clipped output scope; a biological realization sentence; and a LaTeX
radical typo. The known Taylor bias is credited prominently in the abstract.

## Independent computational checks

- 25 literal above-root Kingman histories and ten symbolic conditional means.
- Six symbolic bias/compatibility identities.
- Five pinned-code scalar output expressions checked symbolically after exact
  rational interpretation of numeric literals in the original AST.
- 972 positive rational-interval parameter points.
- 972 certified zero-internal-bias thresholds with a nonzero terminal bias.
- 1,944 certified threshold-side checks.
- 972 additional floating-point replays of the pinned scalar code.

The history replay is credited reuse from the companion first-moment package.
The new estimator, threshold and interval checks are specific to this question.

Final source audit: 62 complete canonical theorem bodies and 30 independent
Palomar targets, with matching target headers, no Solution admissions, and valid
official v0.4 metadata. The seven-page PDF was built twice and visually checked;
the final LaTeX log has no warnings, overflow boxes or unresolved references.

No Lean compilation, kernel verification, runtime axiom audit, Comparator,
NanoDa, independent human review, original-author endorsement or external
Palomar submission is represented as having occurred.
