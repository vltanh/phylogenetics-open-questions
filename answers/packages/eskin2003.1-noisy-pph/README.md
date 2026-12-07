# Correcting and completing diploid genotypes on a perfect phylogeny

The solver minimizes the cost of correcting calls and phasing the corrected and missing calls on one binary perfect phylogeny. It returns the minimum cost, the haplotypes for each individual, and a rooted event tree witnessing compatibility. An ancestral haplotype is optional. [Eskin, Halperin and Karp, §§2.1 and 8](https://doi.org/10.1142/S0219720003000174)

[Manuscript PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean scope](LEAN.md) · [Standalone source archive](palomar-source.zip)

## Running the solver

Install the dependencies from `code/requirements.txt` in a Python environment. Pass an input JSON file to `python code/noisy_pph.py instance.json`. For example:

```json
{
  "genotypes": [[0, 1], [0, 0], [1, null], [2, [0, 3, null]]],
  "root": [0, 0]
}
```

The genotype codes `0` and `1` represent homozygotes. Code `2` represents an unphased heterozygote. An integer call charges zero for matching it and one for either other call. A missing cell is `null` and permits all three calls at zero cost. A three-entry array specifies the costs for calls `0, 1, 2` in that order. A `null` inside such an array forbids that call. Omit the `root` key for free ancestry. The result is JSON `null` when there is no feasible completion.

Tree edges are triples of parent vertex, child vertex and site index, all zero-based. The root is vertex 0. Samples reference vertices in the same order as the two recovered haplotypes. The optional `--eager` flag adds all site-pair blocks up front. The default adds full site-pair blocks only when a candidate violates them.

Run `python -B code/check_noisy_pph.py` to compare the eager and separated encodings with explicit event-tree enumeration. Run `python -B code/oracle.py` for direct phase enumeration, returned witness validation and the free-ancestry anchor checks on synthetic inputs.

## Mathematical scope

The paper proves exact equivalence of the MaxSAT formula, the feasible phasings and their cost. It gives a three-count dynamic program for a prescribed event tree and a fixed-parameter enumeration by site count. It reduces rooted binary minimum flip to complete homozygous calls, including a polynomial anchor reduction for free ancestry. Missing-data hardness with exact observed calls is due to Kimmel and Shamir. Halperin and Eskin handle noisy and missing observations through an approximate phylogeny and a common-haplotype imputation step. [Chen et al., Theorems 2.1 and 3.1](https://doi.org/10.1109/TCBB.2006.26) · [Kimmel and Shamir, §3 and Theorem 3](https://doi.org/10.1142/S0219720005001090) · [Halperin and Eskin, author copy](https://cseweb.ucsd.edu/~eeskin/papers/hap-bioinformatics03.pdf)
