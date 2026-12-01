# Constructing level-1 networks from sparse trinets at bounded treewidth

Local research checkpoint for `bordewich2020.4`, the third question in §5.1 of the [2019 Dagstuhl seminar report](https://doi.org/10.4230/DagRep.9.10.134). The paper claims an exact constructive fixed-parameter algorithm for arbitrary nondense trinet sets using the treewidth of the taxon co-occurrence graph. Its weighted version maximizes the total weight of exactly displayed constraints. It draws on the original restriction convention and the single-exponential unrestricted algorithm in [Huber et al.](https://doi.org/10.1007/s00453-015-0069-8).

The [manuscript](docs/paper.tex) and [compiled PDF](docs/paper.pdf) contain the attachment representation, its compatibility with lowest-stable-ancestor restriction, the amalgamation proof, the explicit binet counterexample, and the graph decomposition algorithm. The [solver](code/solve.py) takes bags, parent indices and weighted ordinary constraints, and returns an optimal witness. It uses the standard library.

Run `python -B code/check.py` from this directory. The successful run checked 10,845 ordinary graph restrictions, 467,640 decorated restrictions, 18,762 compatible decorated joins, 1,296 singleton pastes and 40 weighted instances against exhaustive enumeration. Of 432 ordinary trinet pairs agreeing on their shared two-taxon restriction, 426 had extensions.

## Publication status

The draft is preserved locally at the request to wrap up. The remaining work is independent theorem review, the exact draft Lean statements and proof bodies, comparator targets and registry metadata, package checks, and publication of the standalone branch and question PR. No Lean build or kernel verification has run. No PR or package reference has been published.
