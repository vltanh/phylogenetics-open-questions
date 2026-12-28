# Logarithmic inapproximability for minimum deep coalescence on triplet genes

Under Zhang’s convention of restricting the species tree to each gene’s taxa, minimum deep coalescence on binary single-copy triplet genes has exactly the MinRTI objective. Byrka, Guillemot and Jansson’s logarithmic lower bound therefore rules out constant-factor approximation unless $\mathrm{P}=\mathrm{NP}$.

- [Reduction and source gap](docs/paper.md)
- [Independent path-cost and reduction checks](checks/check.py)
- [Lean statements and scope](lean/palomar/MdcTriplets/formalization.yaml)

Run `python checks/check.py` from this package. The standalone archive preserves the relative paths to the shared tree and cost definitions in the companion MDC package. Run `lake build` from this package’s `lean/` directory.
