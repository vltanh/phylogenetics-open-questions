# Research log: matsen2007.1

Research date: 2026-11-29.

**Status: Claimed — edge-dependent, strictly positive-rate K3P formulation.**

Proof status: source-reviewed, complete draft; uncompiled.

## Question and duplicate audit

The catalogue asks whether exact mixed branch repulsion occurs for any
nontrivial four-state model. It records the obstruction for fewer than
four classes and for arbitrary JC/K2P mixtures, leaving larger mixtures
in other four-state models open. The selected row had no draft directory.

The coordinating agent reconciled the saved inventory of directories
across prior branches, catalogue draft links and fresh all-state GitHub
PR/head searches. Its final refresh covered 258 PRs and 275 remote heads;
main remained `0960bcc7ac47dc7e28b8be676aaefecac5665507`. No prior
`matsen2007.1` attempt was found. This was more than a title-only check:
earlier candidates were rejected when directory inventories revealed
work not obvious from PR names. No previously published directory was
modified by this work.

## Primary sources actually inspected

1. Matsen–Steel (2007), *Phylogenetic mixtures on a single tree can mimic
   a tree of another topology*, Systematic Biology 56, 767–775.
   DOI: https://doi.org/10.1080/10635150701627304
   Author PDF: https://matsen.fhcrc.org/papers/matsen2007phylogenetic.pdf
2. Štefankovič–Vigoda (2007), *Phylogeny of mixture models: robustness of
   maximum likelihood and non-identifiable distributions*, J. Computational
   Biology 14, 156–189.
   DOI: https://doi.org/10.1089/cmb.2006.0126
   Author PDF: https://www.cs.rochester.edu/~stefanko/Publications-new/J12.pdf
3. Allman–Rhodes–Sullivant (2012), *When do phylogenetic mixture models mimic
   other phylogenetic models?*, Systematic Biology 61, 1049–1059.
   DOI: https://doi.org/10.1093/sysbio/sys064
   Author manuscript: https://arxiv.org/pdf/1202.2396

The original and later sources were read for actual conventions and
theorem scope, not only abstracts. The coordinating agent independently
read Allman2012's local-overparameterization section and confirmed that
its four-state dimension count is a suggestion rather than an explicit
strict positive-parameter construction.

## Model-convention audit

Matsen2007 p767 defines a phylogenetic mixture through weighted site
distributions and uses branch-length-set terminology for same-topology
mixtures. The formal work is entirely CFN (p772), where a common generator
and separate edge generators give the same matrix family. The p771
four-state question does not specify a common-generator restriction or a
two-class restriction.

Its cited Štefankovič–Vigoda2007 source, pp157–158, explicitly makes
edge-dependent reversible generators the default unrestricted framework,
with all off-diagonal rates positive and finite positive times. It
separately defines a common-rate framework. The theorem here fits the
first convention exactly. The paper, README, question.json and metadata
all state this scope prominently. No common-Q result is asserted.

Allman2012 allows the still broader irreducible continuous-time framework,
including edge-dependent processes and rate zeros compatible with
irreducibility. Its Theorem1 excludes fewer than four classes when there
are four states. The current certificate has all three K3P rates strictly
positive, meeting the stronger 2007 convention as well.

## Novelty screen

Focused web searches covered exact mixed branch repulsion, four-state
and four-class mimicry, K3P mimicry, tensor-product/quotient constructions,
and the literature citing the 2007 and 2012 work. Results repeatedly led
to the binary examples, the 2012 lower bound and fusion results, generic
identifiability, or mixture-to-mixture nonidentifiability. We did not find
an earlier explicit strict-positive K3P mixture equal to one different
quartet tree. This is a bounded literature screen, not a claim of
exhaustive absence.

Štefankovič–Vigoda's K3P nonidentifiability is already known and is not
rebranded here. Its definition compares mixtures on different trees.
Likewise the common-channel/fusion principle is credited to Allman2012.
The claimed contribution is the exact rational eight-class certificate
with a single JC target, strict rates and an explicitly observed-injective
family, with complete literal-model proof sources.

## Development and stopped strengthening

The first idea was to tensor two binary mimics. This gives a four-class
four-state example with irreducible positive transition matrices, but one
of the three K3P mutation rates is zero. It therefore did not yet meet the
strict 2007 convention. It was superseded by the three-copy quotient
`(x,y,z) -> (x+z,y+z)` over Z2: all three nonzero group moves then have
positive rates. This gives eight classes and, for three identical binary
certificates, a JC target whose transition entries are rational.

The binary search chose source fidelity ratios
`(9/2,1/2,5/2,3/2)`, internal fidelities `15/16,11/12`, and weight
`69/100`. With the first four base fidelities `1/8`, the four-state
certificate is the one now recorded in the paper and proof definitions.
No floating-point fit is part of the result. The final theorem is checked
directly in the observed four-state model; the discovery route is not
an unformalized hypothesis replacing that check.

The four-class irreducible construction, powers-of-two generalizations,
and a general quotient-lifting theorem were not developed into separate
claims. A common-Q construction does not follow from tensoring: the
binary branch-profile ratios vary by edge. The package does not assert
sharpness of eight classes. It includes the clean pendant extension,
with a positive interval of parameters and a strictly varying observed
coordinate, and stops before a larger parameter-region analysis.

## Independent verification

The checker performs exact hidden-state sums for every observed pattern,
not a surrogate invariant-only check. It verifies 256 literal equalities,
256 Fourier checks of those actual distributions, 45 positive stochastic
symmetric edge matrices, eight distinct component laws, and full
normalization. Three rational family parameters add 768 literal equalities
and verify the observed-coordinate polynomial.

The coordinating agent independently recomputed the binary certificate,
the four-state observed identity, and the family polynomial. Core proof
sources and relevant Mathlib APIs were reviewed without Lean compilation.
The independent Challenge imports only Mathlib and reproduces the shared
definitions. Its theorem headers match both the Solution and substantive
library exactly. Proof files contain no added axioms, admissions, or
native-decision shortcuts. Only Challenge targets use placeholders.

## Earlier routes parked during this research batch

`kruskal1977.3` was stopped after a source-first distinction: Kruskal's
**length** counts active arithmetic multiplications and is not tensor rank
for commuting variables. Eliminating independent factors from a minimal
rank decomposition recovers an already-known substitution result, not the
requested length bound. The cited arithmetic elimination can leave a
pure-variable quadratic residual; exact length of the mixed part is not
identified with length of the residual task. Neither the missing theorem
nor a counterexample was established. The adjacent `.4` statement has an
elementary missing-nondegeneracy counterexample and was not packaged as
new research. Sources were Kruskal's corrected author scan
https://three-mode.leidenuniv.nl/pdf/k/kruskal19771984laa.pdf
and van Leeuwen–van Emde Boas's CWI prepublication
https://ir.cwi.nl/pub/9457/9457D.pdf (1976 second edition).

Eriksson2004 `.4` was rejected when the saved inventory revealed a prior
broom directory; `.1/.2` had already been attempted in this session and
were not revisited. McGahan2016 `.1` was also excluded after catalogue
draft links revealed overlapping prior work. These are routing records,
not additional claimed results or new per-question packages.

## Remaining open and formal limitations

- Common-Q K3P formulations across edges/components.
- The minimum mixture count under strictly positive K3P rates.
- A full parameter-space characterization and generic prevalence.
- Four-parameter or more general grafted families beyond the proved
  pendant interval.
- Lean elaboration, kernel checking, executed used-axiom audit and
  Comparator/NanoDa validation. The proof draft is complete but uncompiled.
