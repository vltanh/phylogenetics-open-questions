# Sampling the DLCoal posterior for a fixed gene-tree topology

The draft samples dated locus histories conditional on complete per-species locus counts. It uses a finite coefficient recursion and reconstructed birth–death bridges for this proposal. Bounded daughter-coalescent configuration tables give the probability of the fixed gene topology and support a conditional traceback of the gene-to-locus mapping. Independence Metropolis and rejection sampling target the law underlying the posterior mode in Rasmussen and Kellis (2012, Eq. (4a)). [Manuscript](docs/paper.pdf) · [Sources](docs/SOURCES.md)

The model uses a fixed dated species tree and supplied duplication and loss rates, population sizes and stem-duration law. It covers one sampled allele per locus and also multiple alleles with a supplied partition into observed loci. The running time can grow exponentially with the configurations, and rejection costs depend on the probability of the fixed topology under the count-conditioned proposal.

The Lean proofs cover the bridge-density identity, the finite configuration-path and traceback identities, the rare-count example, and the continuous posterior kernel for a supplied proposal and likelihood. The construction of the complete DLCoal history law and the full sampling implementation are manuscript results. [Theorem alignment and checks](docs/FORMALIZATION.md)

Run the checks from the package directory.

~~~sh
python checks/verify.py
python checks/independent.py
python checks/build_submission.py --check
sha256sum -c submission.sha256
~~~

[Standalone source archive](submission.zip) · [Checksum](submission.sha256) · [TeX](docs/paper.tex) · [Credits](docs/CREDITS.md)
