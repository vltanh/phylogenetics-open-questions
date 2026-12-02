# Bound the output size of parametric processor allocation

`bodlaender2000.1` · Section 5 (Conclusions), p. 186. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-combinatorics/bodlaender2000/paper.pdf#page=20) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-combinatorics/bodlaender2000/questions.toml#L4)

Do algorithms for Parametric Module Allocation exist whose running time has no factor of p (the number of processors) in the exponent?

A draft on GitHub constructs width-one instances with $m$ processors and $m$ modules whose optimum has $m^{\Omega(\log m)}$ affine pieces. This rules out explicit enumeration in time polynomial jointly in those two sizes. A bounded range of costs on a common slope lattice permits output via a bounded number of static allocation calls. The general parameterized bound remains open.

## Results and evidence

- **Explicit parametric allocation diagrams on paths and bounded slope ranges** (partial answer). Explicit output on paths precludes time polynomial jointly in m and p. Polynomially bounded slope variation allows a processor-independent exponent of m. A general bound with an arbitrary prefactor depending on p and width remains unresolved here. [Answer](../../../answers/answer--bodlaender2000.1-parametric-output.json) · [Scope record](../../../relationships/bodlaender2000.1--answer--bodlaender2000.1-parametric-output.json)

Proofs and source comparisons are in [bodlaender2000.1-parametric-output/README.md](../../../answers/packages/bodlaender2000.1-parametric-output/README.md).

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 20.
