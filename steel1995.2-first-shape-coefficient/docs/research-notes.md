# Selection and remaining work

## Why this question

`steel1995.2` asks for exact multistate parsimony formulas that account for tree shape, explicitly including the four-state case. It dates to 1995. A general recurrence was already published in 1996, so reproducing that recurrence alone would not address the intended theoretical gap.

The present result extracts the first shape-dependent coefficient in closed form for every binary tree and alphabet size. It also characterizes exactly the tree statistic visible in that coefficient: the number of cherries. This is an infinite-class partial advance; it does not settle the full distribution.

The repository's existing PR bodies through #52 were checked. Earlier work on binary Fitch support, binary root reconstruction, Tuffley–Steel parameter maximizers and bounded-degree parsimony refinement is distinct. No existing PR was found with this coefficient formula.

## Literature checks

- Original question: Steel and Charleston (1995), Section 3, p. 374. DOI https://doi.org/10.1007/BF02460622. Author PDF: https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/five_surprising.pdf.
- Established general recurrence: Steel, Goldstein and Waterman (1996), Section 4. DOI https://doi.org/10.2307/1428164. Author PDF: https://dornsife.usc.edu/larry-goldstein/wp-content/uploads/sites/221/2023/06/parsimony.pdf.
- The binary distribution was already explicit in Steel (1993), DOI https://doi.org/10.1016/0166-218X(90)90058-K. The `r=2` specialization here is consistent with that published distribution and is not presented as new.
- Hamel and Steel (1997), DOI https://doi.org/10.1137/S0895480194271591, concern averages over random trees and do not provide the present all-fixed-tree third-coefficient formula.
- Searches for exact parsimony counts, score three, cherries, multicolor distributions and subsequent work did not locate this formula. This is an evidence-based novelty assessment, not exhaustive certification.

## A stale alternative excluded

The catalogue's `gascuel2010.1` monotonicity question was considered and excluded. Heyang Li's 2011 report, *Ancestral reconstruction: comparing majority rule with parsimony*, explicitly proves the stated one-lineage monotonicity conjecture as Theorem 2.0.2 and gives a two-lineage extension in Theorem 2.0.3. It should be recorded as existing work rather than offered as a new result.

Primary source: https://www.canterbury.ac.nz/content/dam/uoc-main-site/documents/pdfs/d-other/Ancestral%20state%20reconstruction.pdf, pp. 3–6. This package does not edit that unrelated catalogue row.

## Remaining work

1. Identify the exact additional shape statistics entering degree four and higher. At degree three, cherry count is complete; no higher-degree claim is made.
2. Extend from uniform independent colors to unequal frequencies. Symmetry of root-set coefficients is used essentially here.
3. Extend to nonbinary trees, where both the local merge and cherry interpretation change.
4. Independently review novelty and the mathematical proof.
5. Compile and kernel-check the Lean draft; run the supplied Comparator and axiom audit before claiming machine verification or registry acceptance.
6. If full raw graph-to-parsimony formal semantics is required, add Fitch correctness and the root-set orbit counting bijection. They are cited background here, not axioms added to the Lean theorem.
