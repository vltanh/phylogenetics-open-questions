# Three states suffice for hardness of the phylogenetic number problem

The manuscript proves NP-completeness for unrestricted `ℓ`-phylogeny with at most three states per character and `ℓ` part of the input. The reduction saturates the binary Hamming budget, uses distant marked code fibers to enforce local ternary connectivity, and recovers a perfect phylogeny from disjoint state spans. The constructed instances have `ℓ = Θ(N^(1/3))` for `N` input vectors.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Primary-source audit](SOURCE_AUDIT.md) and [formalization scope](docs/REPORT.md)
- [Exact construction checks](checks/verify.py) and [independent enumeration](checks/independent.py)
- [Standalone source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

Run `python3 checks/verify.py` and `python3 checks/independent.py` from this directory. From `lean`, run `lake build` and `lake env lean scripts/Audit.lean`. The [credits](docs/CREDITS.md) record attribution.
