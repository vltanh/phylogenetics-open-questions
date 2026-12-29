# A linked block likelihood for SNAPP

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source conventions](docs/source-audit.md) · [Proof guide](docs/FORMALIZATION.md) · [Verification](SUBMISSION.md)

**snapp.4 · Claimed · AI reviewed and Lean verified**

[SNAPP](https://doi.org/10.1093/molbev/mss086) scores species trees directly from biallelic markers. This theoretical extension scores an entire finite block of ordered markers jointly. It sums over ancestral recombination graphs, mutations and, for population allele counts, the unobserved phases. An entire region can form one block. Multiplying block likelihoods assumes independence between those blocks.

Each chromosome carries a partial haplotype. Compatible mergers combine constraints, conflicts kill the path, and recombination splits the ancestral material. Stationary weights handle unequal red-to-green and green-to-red rates. The resulting count process propagates along finite branches, convolves at population joins and solves a finite harmonic system at the root. Agreement at linked sites for a pair of chromosomes in a constant population under symmetric mutation has strictly positive covariance for every finite cut rate. The covariance decreases strictly to zero as recombination tends to infinity.

The assumptions include a rooted binary population tree, no migration, constant rates on each population branch, independent site mutations conditional on the genealogy, and stationary allele frequencies shared across populations. The state bound $(n+1)^{3^d-1}$ for sample size $n$ and block width $d$ limits practical use. The [reference implementation](checks/linked.py) targets small instances and a finite prior grid. A native BEAST plugin and practical chromosome-scale inference are outside the claim.

## Evaluate a block

Use Python 3.11 or later. The likelihood and example require only the standard library.

```sh
python3 -B checks/linked.py checks/example.json
python3 -B checks/verify.py
```

The [example](checks/example.json) compares topologies and recombination rates for observations at linked sites. Output is in candidate order. The log likelihood conditions on all sites being variable, and the posterior normalizes the prior times the likelihood.

* `candidates` lists a positive `prior` and a `tree` for each parameter choice. A tree node has either a tip `name` or binary `children`. Each node specifies the per-pair coalescence rate `coal` and the list `cuts` of per-chromosome breakpoint rates between successive sites. Each nonroot node specifies its branch `time`. The root population lasts indefinitely.
* `blocks` lists independent data sets for the candidate trees. The driver reuses the candidate breakpoint vector, so all blocks in a run have equal width. Each block supplies `mutation` as a list of positive rate pairs `[u, v]` in forward directions from zero to one and from one to zero. Numerical inputs may use fractions such as `"1/5"`.
* `samples` assigns a list of groups to each tip. A group can give `{"phased":["01","1-"]}` with a dash for missing data, or `{"n":2,"counts":[1,2]}` for the number of green alleles in each column. A null count masks the column for that group. Separate groups can encode individual genotypes. Use fixed masks or masks independent of genealogy and alleles.
* `variable` defaults to false. If true, the entire block must pass the polymorphism filter. A separate pruning pass sums over possible calls at observed positions, keeping track of which alleles the tips exhibit at each marker. Only assignments with both alleles at every marker enter the conditioning denominator.

The [reference calculation](checks/linked.py) solves the root system over the rationals. On finite branches it rounds the Poisson expansion in both directions and bounds the omitted tail. The function `likelihood_bounds` returns rational endpoints, including for very rare selected events. The program increases the cutoff as needed. It raises an error if the limit of degree 512 or the requested output precision prevents resolution. Grid inference multiplies the probability bounds and prior weights before converting posterior estimates to floating point.

As a check, take one chromosome in each of two populations and a symmetric two-marker model. The patterns `00` and `11` in that order have probability one quarter conditional on variation at both markers. Independent flips of both calls at either marker preserve the model and permute the selected patterns transitively. The [numerical tests](checks/verify_numerics.py) check this identity even when the selection mass is below the binary64 range.

[Lean](lean/PairedMarkers.lean) checks the finite state results, including conditional weighting, averaging over supplied markings, the projected semigroup and the count likelihood. The [proof guide](docs/FORMALIZATION.md) separates the clock assumptions and their probabilistic interpretation from these results. Numerical routines and the posterior example are independent checks.
