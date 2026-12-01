# Small certificates for Minimum Genotype Removal

**Partial for gramm2003-consensus.34.** For genotypes with at most two heterozygous sites, one can find up to $k$ individuals to remove, or certify impossibility, using a search tree of size $O(3^k)$ with a prescribed ancestor or $O(4^k)$ with a free one. The algorithm constructs haplotypes for all retained rows. For arbitrary matrices the time acquires a factor of two for each independent phase bit guessed in rows with at least three heterozygous entries.

At three heterozygous sites per row, arbitrarily long odd cycles yield minimal incompatible sets of individuals. On the graph family in Theorem 3, minimum genotype deletion is exactly Edge Bipartization. The deletion-budget parameter alone on arbitrary inputs remains open in this submission.

Read the [paper](docs/paper.pdf), [TeX source](docs/paper.tex) and [source and verification report](docs/REPORT.md). The [reference implementation](checks/repair.py) returns a deletion set and corresponding haplotypes. Run the independent finite comparison from this directory.

```sh
python -B checks/verify.py
```

The [Lake project](lean/) and [Palomar files](lean/palomar/PhaseObstructions/) contain six target statements. Five implementation proofs remain unfinished. Lean compilation, the axiom audit and Comparator are deferred.
