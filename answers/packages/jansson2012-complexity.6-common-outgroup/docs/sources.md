# Primary-source audit

Checked 29 November 2026.

## Original question

Jansson, Lemence, and Lingas, **The Complexity of Inferring a Minimally Resolved Phylogenetic Supertree**, SIAM Journal on Computing 41(1), 272–291 (2012), DOI [10.1137/100811489](https://doi.org/10.1137/100811489).

Author-hosted primary text: <https://www.df.lth.se/~jj/Publications/minimally_resolved_tr8_SICOMP_2012.pdf>.

- Section 6, p. 290 asks about the complexity and approximability of a tree consistent with the input and with as few additional rooted triplets as possible.
- Section 2.1 sets the leaf universe to the union of labels occurring in the input.
- Section 2.2 specifies BUILD: compute Aho-graph components and recurse with the restricted triplet sets.
- The paper already credits Bryant's small counterexample. We extend that example and prove a general optimum theorem; we do not claim the first observation that BUILD can fail.

## Subsequent resolution and remaining scope

Jansson, Rajaby, and Sung, **Minimal Phylogenetic Supertrees and Local Consensus Trees**, AIMS Medical Science 5(2), 181–203 (2018), DOI [10.3934/medsci.2018.2.181](https://doi.org/10.3934/medsci.2018.2.181).

Author-hosted primary text: <https://www.df.lth.se/~jj/Publications/local_c_t10_AIMS_Medical_Science_2018.pdf>.

- Section 1.1 defines MinIS using total displayed triplets, with a compatible input and the same leaf-union convention. Internal vertices may have any number of children at least two.
- Sections 4 and 6 give the exact exponential algorithm and general NP-hardness, which this package treats as already known.
- Section 8 compares BUILD local consensus with exact MinILC optima on sampled inputs.
- Our two input trees satisfy the source's nonbinary tree definition. Their exact shared input is proved, rather than assumed.

Searches for common-outgroup MinIS and later BUILD approximation results returned these primary papers and related triplet-consistency work, without an identified theorem duplicating the present uniform injection. This is a scoped literature check, not a publication-priority certification.

## Precise boundary

The new claims are an exact algorithm for all common-outgroup inputs, explicit linear-loss BUILD families, and their realization as two-tree local consensus. General MinIS approximation hardness is not established. Total and additional objectives have the same minimizers but different approximation ratios, and are kept separate throughout.
