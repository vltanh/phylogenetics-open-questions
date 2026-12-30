# Exact imperfect phylogenies from incomplete observations

The solver jointly optimizes an unrooted parsimony tree, missing entries
and diploid phase. It links two sites if some admissible completion
realizes all four gametes. The resulting components separate the
optimization exactly. The largest component size is the parameter of
the algorithm.
[Question satya2008.1](../../../questions/satya2008.1.json)

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Reference solver](checks/complete.py) and [verification](VERIFICATION.md)
- [Research note](RESEARCH_NOTE.md) and [Lean scope](lean/palomar/HomoplasyCompletion/formalization.yaml)
- [Standalone source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

Run the exact checks from the package directory with Python 3.10 or later.

    python -B checks/check.py
    python -B checks/independent.py

From the `checks/` directory, import `complete.optimize` with haploid
strings over `01?`. Set `diploid=True` for dosage strings over `012?`.
Dosage 1 is heterozygous and dosage 2 is homozygous for allele 1.
Satya and Mukherjee use symbols 2 and 1, respectively, for these cases.
Set `require_mutation=True` to require a change at every site.

The result contains the optimum score, completed copies by row, a
tree of binary words with Hamming edge costs, and the site components.
Site 0 is the least significant bit. Samples with identical words
may share a vertex. An edge of Hamming cost greater than one may be
subdivided into successive single-site changes.

Ravi Vijaya Satya and Amar Mukherjee posed the question. The-Anh Vu-Le
directed the work. OpenAI Codex contributed the mathematics, solver,
checks and formalization.
