# A direct prior on the CAT profile count

Lartillot and Philippe's model counts the occupied substitution profiles among sites. The draft puts a prior directly on that count for a given alignment length. It also gives a distinct prior on the total number of components, which can include empty labels. Both models use the original profile-specific rate normalization and site likelihood. [Manuscript](docs/paper.pdf) · [Original question](https://doi.org/10.1093/molbev/msh112)

One backward count table gives the exact conditional prior on a proposed group of sites. A Metropolis–Hastings update uses likelihoods at those sites and retains the profiles represented outside the group. An occupied-count prior can have gaps. Its choices at different alignment lengths must satisfy the partition consistency condition to define a projective law.

The Lean package verifies the allocation count recursion, occupancy and capacity facts, conditional weighting and telescoping, and pointwise acceptance identities. The manuscript gives the probability-kernel construction, triangular inversion criterion, and complexity calculation. The executable examples use exact rational arithmetic and synthetic symbols. Native PhyloBayes integration and empirical mixing comparisons remain open. [Formalization and source scope](LEAN.md)

Run from the package directory.

~~~sh
python -B checks/verify.py
python -B checks/independent.py
python -B checks/package.py --check
sha256sum -c palomar-source.zip.sha256
~~~

[TeX](docs/paper.tex) · [Standalone source archive](palomar-source.zip)
