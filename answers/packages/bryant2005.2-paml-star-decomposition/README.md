# A six-taxon inconsistency of likelihood star decomposition

For Bryant's question [bryant2005.2](../../../questions/bryant2005.2.json), the draft proves that the exact-likelihood no-clock star-decomposition rule is inconsistent under correctly specified JC69. On a family of six-leaf binary trees with positive lengths, the first step almost surely selects a split absent from the generating tree for every sufficiently large sample size. Each later refinement preserves that split.

The mathematical rule follows the documented first-step search in Yang's manual and the archived BASEML implementation. Exact candidate scores define the statistical theorem. Separate executable demonstrations show the same wrong choice in BASEML 4.10.10 and in a historical PAML 1.2 build with two C linkage declarations adjusted for GCC. [Bryant, §4](https://www.maths.otago.ac.nz/~dbryant/Papers/05UniqueNJ.pdf#page=10), [Yang's manual, p. 33](https://web.mit.edu/6.891/www/lab/pamlDOC.pdf#page=34), [PAML 1.2 source](https://github.com/abacus-gene/paml/blob/0c9b4d1b5512efd973eccfad16e896902cb96032/treesub.c#L1274-L1479).

- [Draft paper in TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Exact rational score certificate](checks/verify.py)
- [BASEML demonstration](checks/baseml_demo.py)
- [Draft Lean definitions](lean/StarDecomposition/Defs.lean) and [results](lean/StarDecomposition/Results.lean)
- [Standalone Palomar source](submission/palomar-source.tar.gz)
- [Formalization scope](docs/FORMAL_SCOPE.md) and [credits](docs/CREDITS.md)

Run the certificate with Python 3 and its standard library.

    python checks/verify.py

The BASEML demonstration takes an executable and a fresh output directory. Its default is a deterministically rounded 300,000-column alignment with the short internal-edge fidelity set to 49/50.

    python checks/baseml_demo.py /path/to/baseml /path/to/new-output-dir

The legacy PAML source is pinned to commit 0c9b4d1b5512efd973eccfad16e896902cb96032. To reproduce the historical check with GCC, remove the leading static qualifier from the definitions of SeqDistance and ancestor in treesub.c and compile baseml.c, tools.c and eigen.c with -std=gnu89 -fcommon -O2 -lm. Pass --legacy-1-2 to the script with this executable. The maintained demonstration uses PAML 4.10.10 at commit 4c7902fe972737ef5e80bb18f159a6e6acace3d3.

The four Lean targets have unfinished proofs. Lean and Palomar Comparator were deferred.
