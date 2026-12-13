# Rank and girth bounds for minimum perfect phylogeny haplotyping

This draft addresses [vaniersel2008.8](../../../questions/vaniersel2008.8.json).
A real-rank and a binary-rank identity transfer connectivity information about every feasible pairing graph to the genotype matrix. Without coloops in the binary heterozygosity rows, any PPH feasibility solver yields a (4/3)-approximation for MPPH. The bound improves to (g/(g-1)) when every even circuit in those rows has size at least the even integer (g). An explicit family makes the latter guarantee sharp for arbitrary feasibility outputs. The paper also gives a (595/594) inapproximability bound for feasible MPPH matrices with at most three heterozygous entries per row and column.

Van Iersel et al. give APX-hardness for PH and MPPH on bounded matrices in Theorems 1–2 and pose the approximation and ILP comparison question in Section 5, p. 311. The prior repository result gives a universal factor-two MPPH guarantee using exact coordinate reduction before a feasibility solve. [Van Iersel, Keijsper, Kelk and Stougie (2008)](https://doi.org/10.1109/TCBB.2007.70232) · [Merged PR #451](https://github.com/vltanh/phylogenetics-open-questions/pull/451)

The real-rank lower bound, pairing incidence matrix and full rank of perfect haplotypes have published precedent. The guarantee here uses binary row circuits to bound every feasible output deterministically, without a random-pairing assumption. The quantitative hardness corollary uses the earlier exact vertex-cover reduction and the published hard approximation factor for 3-regular vertex cover. The rank certificate compares objective values with exact optimization. Practical ILP runtime remains a separate question. [Brown and Harrower (2006), Section 3](https://pubmed.ncbi.nlm.nih.gov/17369639/) · [Bafna et al. (2004), Section 4](https://doi.org/10.1089/cmb.2004.11.858) · [Chlebík and Chlebíková (2006), Corollary 18](https://doi.org/10.1016/j.tcs.2005.11.029)

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Polynomial algorithm and certificates](checks/approximation.py) and [finite checks](checks/verify.py)
- [Lean draft](lean/MPPHRank/Results.lean), with eight unfinished proofs
- [Standalone Palomar archive](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256)

Run `python checks/verify.py`, `python checks/sync_palomar.py` and `python checks/package.py` from this package. The checks compare exact phasings, graph components, ranks, sharp witnesses, and vertex-cover extraction. Lean and Comparator execution are deferred.

The original authors are credited in the draft and cited sources. The-Anh Vu-Le directed the catalogue research. OpenAI Codex developed the deterministic bounds, examples and quantitative transfer and wrote the package.
