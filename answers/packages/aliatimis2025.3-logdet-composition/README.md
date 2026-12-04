# LogDet distances with nonstationary substitutions under the multispecies coalescent

A deterministic population-specific mutation schedule can change nucleotide composition and give noncommuting transition matrices. With coherent ancestral compositions, pair frequency matrices still give an additive population logDet distance with nonnegative explicit edges. A strict four-taxon example recovers the true split by logDet while both Hamming and Jukes–Cantor favor a false split. The example stays within the Jukes–Cantor correction's domain. For independent equal-weight loci, a separate correction targets the leading sampling bias of the empirical logDet distance. [Manuscript PDF](docs/paper.pdf) · [TeX source](docs/paper.tex)

The population result conditions on the demographic tree and uses a common deterministic mutation schedule across loci. Its effective logDet lengths include a coalescent contribution. The bias correction applies to a fixed interior pair table and a cutoff below its smallest singular value and minimum marginal entry. Its guarantee concerns asymptotic bias as the number of independent loci grows.

Install the pinned NumPy and SciPy in `checks/requirements.txt` and run `python checks/verify.py` from the package root. The code evaluates the finite-epoch frequency update and the locus-based curvature correction. The checks use synthetic model inputs. [Implementation](checks/logdet.py) · [Checks](checks/verify.py) · [Source audit](SOURCE_AUDIT.md)

The Lean draft leaves seven theorem proofs unfinished and records the algebraic, example and derivative targets. The manuscript gives the coalescent and sampling arguments. Lean and Comparator execution were deferred. The source archive bundles the pinned Lean/Mathlib project, Palomar targets, manuscript and tests. [Archive](submission/palomar-submission.tar.gz) · [SHA-256](submission/SHA256SUMS)

Georgios Aliatimis, Ruriko Yoshida, Burak Boyacı and James A. Grant formulated the question. The-Anh Vu-Le directed the research. OpenAI Codex assisted with the mathematical derivations, source audit, computational checks and Lean draft.
