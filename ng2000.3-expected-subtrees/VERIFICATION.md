# Verification record

## Completed

- The mathematical reduction was reviewed independently by the coordinating agent. The review checked the exact-probability interpretation, LCA-depth geometry, paired-event support forcing, the endpoint expectation argument, the sparse local-query scheme and tie-breaking.
- Ordinary nested rooted trees give 120,078 exact restriction/LCA comparisons and 23,724 support-inequality comparisons, covering every rooted binary tree on three through six leaves.
- All 4,096 betweenness families on four labels were compared through actual tree-depth witnesses and all linear orders. The 127 satisfiable families supplied 384 exact half/half tree-pair witnesses, all passing literal induced-tree restrictions.
- `lean/scripts/check_sources.py` checks 11 target signatures, byte-identical copied definitions, independent Challenge/Solution imports, module headers, matching metadata copies, and absence of admissions/custom axioms outside the Challenge.
- The four-page manuscript was typeset twice to resolve references and rendered for visual inspection.

The finite checks do not enumerate all distributions, and are not the proof of NP-hardness; the unrestricted reduction is the mathematical proof.

## Explicitly not executed

Lean elaboration/compilation; Lean kernel proof replay; the executable axiom audit; Comparator; NanoDa; Palomar submission or external acceptance. The sources are a reviewed draft, not a kernel-verified formalization.

## Paper-to-Lean boundary

The main exact reduction, concrete word geometry, finite real-distribution support argument, raw query count, proper queries and two-tree witness characterization have complete Lean proof drafts. The paper's standard NP-membership argument, bit complexity and the invocation of published BETWEENNESS hardness are outside Lean scope. No theorem is claimed to formalize complexity classes or a Turing machine.
