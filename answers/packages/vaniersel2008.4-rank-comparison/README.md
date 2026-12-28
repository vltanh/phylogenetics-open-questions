# Comparing haplotype parsimony with and without a perfect phylogeny

Partial answer to [vaniersel2008.4](../../../questions/vaniersel2008.4.json).

- If an input admits a perfect phylogeny, any compatible choice of explaining pairs costs at most twice the PH optimum. An input rank gives tighter additive bounds and a cubic decision kernel for PH on this promised domain.
- Unrestricted PH has a polynomial kernel in the haplotype budget (s). It retains (O(s^3)) columns and (O(s^5)) ternary entries. The reduction preserves each original heterozygosity bound.
- A cycle family at row bound 3 and column bound 2 has exact optima (n+1) for PH and (lceil 3n/2ceil) for MPPH.

The full complexity comparison and the optimal approximation guarantees remain open here. The cycle family measures the gap between the exact objectives on the same input.

[Draft paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source audit](docs/SOURCES.md) · [Lean scope](docs/FORMAL_SCOPE.md) · [Palomar archive](submission/palomar-source.tar.gz)

Run `python checks/verify.py` to verify the small matrices and the constructive lifting implementation. Run `python checks/package.py --check` to compare the archived draft to the sources. Lean compilation was deferred and eight proof targets remain unfinished.
