# Selection, outcome and remaining work

**Status: Partial.** Only the Minimum Species Removal part is settled by the current result.

## Original question

`dondi2014.3`, Dondi, El-Mabrouk and Swenson, *Gene tree correction for reconciliation and species tree inference: Complexity and algorithms*, Journal of Discrete Algorithms 25 (2014), 51–65, Section 6: kernelization of MinLeafRem and MinSpecRem.

The catalog classifies this as an open theoretical question. The source gives an O(3^k poly(input)) branching algorithm; this does not imply a polynomial kernel.

## Why selected

The question is longstanding, precise, and asks for a complexity result in the original correction model. The reviewed repository files and 200 recent/historical PR records contained no previous attempt at this question. Bounded primary-source searches for the named problems, kernelization, later correction work, and the authors' publication lists found no corresponding kernel lower bound. This is a priority audit, not a guarantee against all unpublished or differently named work.

An earlier candidate, `eulenstein1998.1`, was dropped immediately after locating Zhang's *From Gene Trees to Species Trees*, SIAM Journal on Computing (1999), DOI10.1137/S0097539798343362, whose abstract explicitly says it answers the earlier loss-enumeration question. No new result is claimed for that candidate.

## What is established

- Exact CNF-to-MinSpecRem reduction: budget n and 3n+6 species.
- One fully sampled binary gene tree and one binary species tree.
- Bijection between assignments and repairs; all feasible repairs use exactly the budget.
- No polynomial compression in budget plus species count unless NP is contained in coNP/poly.
- Parsimonious counting hardness and #P-completeness of counting repairs within a budget.

## What remains open here

- Polynomial kernelization for individual-leaf removal (the other half of `dondi2014.3`).
- Kernelization under bounded gene-copy multiplicity or additional structural restrictions.
- Improved fixed-parameter running-time bases and useful practical preprocessing.

The tempting static forbidden-triplet hitting-set reduction does not settle these questions: removing labels may turn an apparent duplication into a non-apparent one. Our clause gadget uses precisely this non-monotone behavior. A constant-size forbidden-subset argument cannot be assumed.
