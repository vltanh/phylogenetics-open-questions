# Bound-preserving direct encodings for parsimony haplotyping

This package addresses [vaniersel2008.5](../../../questions/vaniersel2008.5.json).
It gives a polynomial-time test and a direct MPPH-to-PH encoding for the instances that pass it. The encoding preserves the optimum and both heterozygosity bounds. A second result classifies universal haplotype codes that preserve all row resolutions, and shows why they cannot translate between the two objectives in general.

The source asks the question in Section 5, p. 311. Its Theorems 4 and 5 already give MPPH-to-PH encodings for the row bound two and the column bound one, respectively. The tag criterion contains the latter case and includes instances with row bound three and column bound two. [Van Iersel, Keijsper, Kelk and Stougie (2008)](https://doi.org/10.1109/TCBB.2007.70232)

Ding, Filkov and Gusfield give a linear-time PPH feasibility algorithm in Section 5 and represent families of feasible solutions by shadow trees. Their problem places no minimum-cardinality constraint. This package uses an affine phase description to test whether choices can be made independently across rows and which haplotypes the resulting solutions may share. [Ding, Filkov and Gusfield (2006)](https://doi.org/10.1089/cmb.2006.13.522)

The catalogue and all-state pull request audit found no earlier package for this exact question. The adjacent bounded algorithms and cost-gap results study different claims. [vaniersel2008.3 PR #1297](https://github.com/vltanh/phylogenetics-open-questions/pull/1297) · [vaniersel2008.4 PR #1327](https://github.com/vltanh/phylogenetics-open-questions/pull/1327)

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Encoding and solution maps](checks/encoding.py) and [finite checks](checks/verify.py)
- [Lean draft](lean/HaplotypeEncoding/Results.lean), with seven unfinished mathematical proofs
- [Standalone Palomar source archive](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256)

Run `python checks/verify.py`, `python checks/sync_palomar.py` and `python checks/package.py` from this package. The Python verification compares the affine representation and both solution maps against enumeration of small Boolean matrices. Lean and Comparator execution are deferred.

The authors of the source posed the question and proved the earlier bounded encodings. The-Anh Vu-Le directed the research. OpenAI Codex developed the new arguments, wrote the package and prepared the draft Lean statements.
