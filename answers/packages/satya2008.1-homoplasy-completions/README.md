# Exact imperfect phylogenies from incomplete haplotypes and genotypes

The package answers [satya2008.1](../../../questions/satya2008.1.json).
It finds an optimal unrooted parsimony tree and a compatible completion
jointly. The method handles both haploid and unphased diploid inputs with
missing values. A pair of sites is linked when one legal completion can
exhibit all four gametes. The resulting components can be optimized
independently and recombined into an optimal tree. Runtime is
fixed-parameter tractable in the largest component size.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Reference implementation](checks/complete.py) and [exhaustive checks](checks/check.py)
- [Lean definitions](lean/HomoplasyCompletion/Defs.lean) and [draft targets](lean/HomoplasyCompletion/Main.lean)
- [Standalone Palomar archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

## Running the reference

Run `python3 checks/check.py` from this directory. No third-party Python
dependencies are needed. From a Python program, call `complete.optimize(rows)`
with haploid strings over `01?`. Use `diploid=True` for dosage strings
over `012?`, where 1 means heterozygous and 2 means homozygous for allele 1.
Satya and Mukherjee's notation swaps these two symbols. Use
`require_mutation=True` to require at least one edge change at every input
site, so a score equal to the site count realizes their definition of a
perfect phylogeny. The tuple returned contains the optimal score, the
ordered completed copies by row, a tree of numbered binary words with
Hamming edge costs, and the list of site components. Site 0 is the
least significant bit. Samples with identical words may share a vertex.

The checks compare 5,609 inputs against exhaustive cube optimization and
verify phase, dosage constraints, tree connectivity and substitution
counts. The two 96-site benchmarks have 241 observations per matrix,
48 components and exact score 144. Dense overlap in missing data can
produce large components. Cost is optimized for the stated observation
model, with no recovery guarantee for the true evolutionary history.

## Source and Lean scope

Satya and Mukherjee give the incomplete observation models and pose the
extension. The complete-data decomposition used here is Sridhar et al.'s
Theorem 3. Their direct genotype solver describes an exact algorithm for
complete dosage vectors and pre-imputes missing entries in the LPL example.
The present result applies before the choice of a completion. The
repository and all-state PR history were searched for the question ID and
equivalent incomplete-data parsimony results. [Original formulation](https://doi.org/10.1109/TCBB.2007.70218) · [Complete-data decomposition](https://www.cs.cmu.edu/~guyb/papers/SLBRRS07.pdf) · [Direct genotype parsimony](https://doi.org/10.1186/1471-2105-8-472)

The archive pins Lean 4 v4.37.0-rc1, Mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and its transitive dependencies.
The seven unfinished Lean targets cover the row-mask recurrence, potential
conflicts, gluing of completions and the conditional cost decomposition.
The complete-data decomposition is an explicit hypothesis for the cost
theorem. Cube search, weighted lifting and its implementation are audited
in the paper and executable checks. Lean and Comparator were deferred.

Ravi Vijaya Satya and Amar Mukherjee posed the question. The-Anh Vu-Le
directed the work. OpenAI Codex developed and drafted the proofs,
implementation, tests and Lean declarations.
