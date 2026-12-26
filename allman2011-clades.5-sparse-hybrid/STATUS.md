# Status: Partial

## Established in the manuscript and source draft

Sparse exact invariant evaluation, conservative hierarchy construction,
compatible-anchor retention, an explicit finite-data recovery theorem,
sharp perturbation control, literal tree-score identities, resource counts
and finite second-moment calibration. The general proofs allow arbitrary
finite taxon sets. The supplied rational CLI implements the same sparse rule.

A generic MSC consistency application follows mathematically from the cited
2011 identifiability/high-frequency results and standard concentration.
This application is not an end-to-end kernel formalization of the MSC.

## Already answered in the literature

Original STAR is a consistent method based only on clade frequencies:
Allman, Degnan and Rhodes (2013), DOI 10.1089/cmb.2012.0101. Consequently the
broad existence of a consistent clade-summary method was already settled.
Greedy consensus inconsistency and the underlying clade invariants are also
published results. No novelty is claimed for them.

## Remaining

The original authors' finite-data accuracy goal remains open. We have one
exact positive-branch example and a generic asymptotic theorem, not evidence
of superiority on typical biological datasets. Stronger variance calibration,
gene-tree inference error, missing taxa, multiple alleles and correlated
loci require further work. Uniform positive model separation is unavailable
near short-branch or exceptional parameter sets.

## Verification

33 independently specified target headers and literal definitions are
synchronized. Exact arithmetic checks pass. Lean was source-reviewed but not
compiled; kernel/Comparator/NanoDa/axiom-audit execution remains pending.
No Palomar submission was made. Historical priority needs specialist review.
