# Saturation and whole-locus deletion in STEAC

For a fixed phylogeny under clock Jukes–Cantor mutation, the probability that a locus contains a pair with a saturated estimate decays as a power of its length. The exponent is the ancestral pair coalescence rate divided by four times the JC decay rate. The constant accounts for correlations among pairs crossing the last gene-tree split. This gives a sharp all-finite threshold for literal STEAC. The published Algorithm 2 instead deletes the entire saturated locus. Its UPGMA procedure is consistent on a rooted trio for every fixed locus length of at least two, and on general fixed clock trees when both locus size and count grow under homogeneous coalescence. One-locus METAL strictly outperforms trio deletion with uniform ties and fallback. [Draft PDF](docs/paper.pdf) · [TeX](docs/paper.tex)

Uniform finite-sample expected RF ordering for the published method and general species trees remains open in this package. The exact grid-floor cap is a separate estimator.

Install the pinned dependencies in `checks/requirements.txt`, then run `python checks/verify.py` from this directory. The tests compare pair saturation integrals with rational finite-count laws, check the scalar tail constant and a joint special case, and enumerate three-taxon site strings for the deletion proof. [Checks](checks/verify.py) · [Source audit](SOURCE_AUDIT.md)

The Lean draft contains seven unfinished theorem proofs. It covers the scalar tail and probability targets, finite cap, and the trio swap identities. The manuscript proves the full last-split law and algorithmic consistency. Lean and Comparator execution were deferred. [Standalone Palomar source](submission/palomar-submission.tar.gz) · [SHA-256](submission/SHA256SUMS)

Georgios Aliatimis, Ruriko Yoshida, Burak Boyacı and James A. Grant formulated the question. The-Anh Vu-Le directed the research. OpenAI Codex assisted with the source audit, proofs, checks and Lean draft.
