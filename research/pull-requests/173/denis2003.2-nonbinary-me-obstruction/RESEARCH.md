# Research record and scope

Date: 29 November 2026. Question source: `questions.tsv`, `denis2003.2`.

## Selection

This is a 2003 distance-based gene-tree question with a concrete yes/no interpretation. A positive quartet obstruction gives a direct answer to an unrestricted extension, and a complete weight characterization has more value than another sufficient local bound. Existing branches and PR ledgers were checked before selection; no directory or attempt for `denis2003.2` was found.

Previously worked distance questions were excluded: `tria2010.3`, `gilks2011.1`, `kim2019.1`, `fasttree.1`, and the parked BNNI consistency route. `bionj.2/.3` and `farach1995.1` were already investigated in the earlier gene-tree ledger. This track did not revisit them.

The initial candidate scan considered `gilks2011.2–.5`, `levy2005.3`, and `misawa2012.5`; none received a claimed result. Generic covariance propagation, generalized least squares, and dependence-robust variance estimates risked reproducing existing methods. The first exact star calculation instead exposed the nonbinary obstruction, and effort moved to it.

## Source audit

- **Denis–Gascuel (2003)**, DOI `10.1016/S0166-218X(02)00285-8`: publisher abstract read. It confirms the special object-weighted model between OLS and WLS and the consistency result. The original 2003 discussion could not be fetched through publisher, author-hosted, CiteSeer or archive routes. Thus the exact nonbinary question is attributed through the catalogue, not misrepresented as directly read. The mathematical paper explicitly defines its unresolved-candidate interpretation.
- **Gascuel–Bryant–Denis (2001)**, DOI `10.1080/106351501753328767`: primary PDF text retrieved in search. The factorized variance `1/(wi wj)` is their taxon-weighted-LS model. Their displayed p.624 six-taxon WLS example concerns a general variance matrix. Their distinctions among all-BL, positive-BL, absolute-BL and non-negative-BL are material; we do not conflate an unrestricted LS fit with a constrained one.
- **Willson (2005)**, DOI `10.1016/j.dam.2005.03.005`: general consistent linear-score formulas are established background. The use of cut coefficients and linear-score comparison is not claimed as a new idea.
- **Mihaescu–Pachter (2008)**, DOI `10.1073/pnas.0802089105`: independence-of-irrelevant-pairs and semimultiplicative variance characterizations are prior edge-estimation theory, credited rather than repackaged.

Searches targeted object/taxon-weighted minimum evolution, nonbinary or unresolved candidates, star counterexamples, and the named primary papers. No prior source for the exact quartet weight cone, sharp ratio `7+4√3`, or the displayed positive family was located. This is a bounded novelty check, not a guarantee of priority.

## What is established

The complete quartet WLS formulas, actual minimization, classification, exact weight criterion, sharp universal weight range, positive family, finite supported-cut extension, and score-order robustness are proved in the draft. The exact checks independently solve normal equations and evaluate literal graph paths. The family is unrestricted in its continuous parameters and admits binary source trees with arbitrarily many leaves.

The finite split-incidence theorem is stronger algebraically than its tree interpretation: no compatibility assumption is needed for the normal-equation identity. Compatibility is used only to interpret those columns as a physical phylogenetic tree. This separation is stated identically in the paper and coverage map.

The rational witness also disproves the nonnegative-constrained variant even with binary candidates: both wrong binary refinements have the same fitted star lengths and a zero internal edge. An exact quadratic loss-gap identity proves actual constrained minimization. All 32 active faces on each wrong topology were independently enumerated as a check. This is one constrained-fit obstruction, not a classification of all nonnegative-fit cases.

## What remains open or unverified

- The original authors' intended distinction between nonbinary truth and nonbinary candidates needs checking against the inaccessible final discussion.
- A full classification for arbitrary higher-degree nonbinary candidates is not given. The sharp weight threshold is a quartet/star result.
- The full statistical behavior of data-dependent variance estimates, and empirical applicability to substitution-model variances, are not established.
- The score-error radius does not assert branch positivity throughout the entire perturbation box.
- The Lean source is uncompiled. Elaboration, kernel validation, dependency audit, Comparator, NanoDa, human review and external Palomar submission remain pending.

## Reproduction and stopping rule

The package preserves the useful complete result rather than extending indefinitely into every least-squares convention. Run `python checks/verify.py` and `python lean/scripts/sync_package.py --check`. The next formal step is compiler/comparator validation; the next research step is original-source and specialist novelty review, followed by higher-degree classifications if useful.
