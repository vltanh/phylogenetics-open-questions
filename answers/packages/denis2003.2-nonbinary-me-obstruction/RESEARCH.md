# Research record and scope

Research date: 29 November 2026. Source and integration verification: 30 November 2026. Question source: `questions.tsv`, `denis2003.2`.

## Selection

This is a 2003 distance-based gene-tree question with a concrete yes/no interpretation. A positive quartet obstruction gives a direct answer to an unrestricted extension, and a complete weight characterization has more value than another sufficient local bound. Existing branches and PR ledgers were checked before selection; no directory or attempt for `denis2003.2` was found.

Previously worked distance questions were excluded: `tria2010.3`, `gilks2011.1`, `kim2019.1`, `fasttree.1`, and the parked BNNI consistency route. `bionj.2/.3` and `farach1995.1` were already investigated in the earlier gene-tree ledger. This track did not revisit them.

The initial candidate scan considered `gilks2011.2–.5`, `levy2005.3`, and `misawa2012.5`; none received a claimed result. Generic covariance propagation, generalized least squares, and dependence-robust variance estimates risked reproducing existing methods. The first exact star calculation instead exposed the nonbinary obstruction, and effort moved to it.

## Source audit

- **Denis–Gascuel (2003)**, DOI `10.1016/S0166-218X(02)00285-8`: the original published article was read from the catalogue paper collection. Section 2, pp. 66–67, defines binary source and candidate trees and unrestricted real fitted branch lengths. Model (3) has pair variances `1/(wi wj)` and zero covariances, exactly the model here. Theorem 2, p. 75, proves consistency for all-BL, absolute-BL and positive-BL lengths. Section 5, p. 76, proposes relaxing tree degree to permit nonbinary trees without restricting that proposal to true polytomies. The positive unresolved-candidate obstruction therefore refutes this unrestricted extension. On its strictly positive fits all three length conventions coincide.
- **Gascuel–Bryant–Denis (2001)**, DOI `10.1080/106351501753328767`: primary PDF text retrieved in search. The factorized variance `1/(wi wj)` is their taxon-weighted-LS model. Their displayed p.624 six-taxon WLS example concerns a general variance matrix. Their distinctions among all-BL, positive-BL, absolute-BL and non-negative-BL are material; we do not conflate an unrestricted LS fit with a constrained one.
- **Willson (2005)**, DOI `10.1016/j.dam.2005.03.005`: general consistent linear-score formulas are established background. The use of cut coefficients and linear-score comparison is not claimed as a new idea.
- **Mihaescu–Pachter (2008)**, DOI `10.1073/pnas.0802089105`: independence-of-irrelevant-pairs and semimultiplicative variance characterizations are prior edge-estimation theory, credited rather than repackaged.

Searches on 29–30 November 2026 targeted object/taxon-weighted minimum evolution, nonbinary or unresolved candidates, star counterexamples, and the named primary papers. No prior source for the exact quartet weight cone, sharp ratio `7+4√3`, or the displayed positive family was located. This is a bounded novelty check, not a guarantee of priority.

## What is established

The complete quartet WLS formulas, actual minimization, classification, exact weight criterion, sharp universal weight range, positive family, finite supported-cut extension, and score-order robustness are proved in the manuscript and verified in the pinned Lean development. The exact checks independently solve normal equations and evaluate literal graph paths. The family is unrestricted in its continuous parameters and admits binary source trees with arbitrarily many leaves.

The finite split-incidence theorem is stronger algebraically than its tree interpretation: no compatibility assumption is needed for the normal-equation identity. Compatibility is used only to interpret those columns as a physical phylogenetic tree. This separation is stated identically in the paper and coverage map.

The rational witness also disproves the nonnegative-constrained variant even with binary candidates: both wrong binary refinements have the same fitted star lengths and a zero internal edge. An exact quadratic loss-gap identity proves actual constrained minimization. All 32 active faces on each wrong topology were independently enumerated as a check. This is one constrained-fit obstruction, not a classification of all nonnegative-fit cases.

## What remains open or unverified

- Nonbinary truth with an exclusively binary candidate set is a separate restricted formulation. The published final discussion does not specify that restriction, and this package does not resolve it.
- A full classification for arbitrary higher-degree nonbinary candidates is not given. The sharp weight threshold is a quartet/star result.
- The full statistical behavior of data-dependent variance estimates, and empirical applicability to substitution-model variances, are not established.
- The score-error radius does not assert branch positivity throughout the entire perturbation box.
- Human specialist review, definitive historical priority and external Palomar submission remain pending. The pinned build, full declaration axiom audit and all 18 Comparator checks passed with both NanoDa and Lean default kernels.

## Reproduction and stopping rule

The package preserves the useful complete result rather than extending indefinitely into every least-squares convention. Run `python checks/verify.py` and `python lean/scripts/sync_package.py --check`. Pinned compiler, declaration-audit and Comparator validation have passed. Specialist novelty review and higher-degree classifications remain possible research directions.
