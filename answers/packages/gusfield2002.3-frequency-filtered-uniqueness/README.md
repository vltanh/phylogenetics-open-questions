# When is perfect phylogeny haplotyping unique under the coalescent?

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source conventions](docs/source-audit.md) · [Proof guide](docs/FORMALIZATION.md) · [Local checks](SUBMISSION.md)

**gusfield2002.3 · Claimed · AI reviewed and Lean verified**

The unfiltered sample-size conjecture in [Gusfield, p. 172](https://www.cs.columbia.edu/4761/papers/gusfield-hap.pdf) fails for the constant-size Kingman coalescent. Take $n=m^2$ diploid individuals with $m$ even segregating sites. Then $m\log m/n$ tends to zero. Even with a known ancestral haplotype, a mutation private to a copy can move to its partner without changing the observed genotypes. Another heterozygous column distinguishes the resulting phases.

* **Fixed segregating sites.** Place $m$ mutations independently by branch length on an unweighted draw of the genealogy. The probability of unique phase tends to zero. This holds whenever $m$ tends to infinity and $\log n=o(m)$.
* **Conditioned Poisson mutations.** Fix the mutation rate and condition on exactly $m$ segregating sites. Along the quadratic sequence the probability of nonunique phase has lower limit at least $1/36$.
* **Minor allele filtering.** For any compatible matrix with each allele present in at least a fraction $\rho>0$ of sampled copies, uniform pairing gives failure probability at most $\exp(-\rho^2 n/2)/\rho$ when $\rho n\ge1$. The bound is independent of the site count.

[Lean](lean/FrequencyUniqueness.lean) proves the finite bounds and limits from explicit clock and pair laws or projected merger probabilities. The paper derives these inputs from the Kingman construction. The [proof map](docs/theorem-map.tsv) links the numbered results to [Challenge](lean/palomar/FrequencyUniqueness/Challenge.lean), [Solution](lean/palomar/FrequencyUniqueness/Solution.lean) and [Comparator](lean/palomar/FrequencyUniqueness/comparator.json).

Use Python 3.11 or later to compute the filtered and unfiltered estimates or run the independent checks.

```sh
python3 -B checks/sample_bound.py 3000 --maf 1/20
python3 -B checks/coalescent_bound.py 100000000 10000 --theta 1
python3 -B checks/verify.py
```
