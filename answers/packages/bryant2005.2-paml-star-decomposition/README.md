# A six-taxon inconsistency of likelihood star decomposition

For [Bryant’s consistency question](../../../questions/bryant2005.2.json), the draft proves that exact-likelihood no-clock star decomposition is inconsistent under correctly specified JC69. For a family of six-leaf generating trees with positive lengths, the first step almost surely selects an incompatible split at all sufficiently large sample sizes. Each later refinement preserves that split.

Yang’s manual and the pinned PAML code describe the greedy search. The asymptotic theorem uses exact maximization for each candidate. Finite demonstrations use the numerical optimizers in the pinned PAML releases. [Bryant, §4](https://www.maths.otago.ac.nz/~dbryant/Papers/05UniqueNJ.pdf#page=10) · [Yang’s manual, p. 33](https://web.mit.edu/6.891/www/lab/pamlDOC.pdf#page=34) · [PAML 1.2 source](https://github.com/abacus-gene/paml/blob/0c9b4d1b5512efd973eccfad16e896902cb96032/treesub.c#L1274-L1479)

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Rational coefficient certificate](checks/verify.py), [independent exact check](checks/verify_independent.py), and [BASEML demonstration](checks/baseml_demo.py)
- [Lean scope](docs/FORMAL_SCOPE.md), [registered Solution](lean/palomar/StarDecomposition/Solution.lean), and [Comparator configuration](lean/palomar/StarDecomposition/comparator.json)
- [Standalone source archive](submission/palomar-source.tar.gz) and [checksum](submission/SHA256SUMS)

Run the exact checks using the Python standard library.

    python3 -B checks/verify.py
    python3 -B checks/verify_independent.py
    python3 -B checks/package.py --check

The BASEML demonstration takes an executable and a fresh work directory. The default is a deterministically rounded 300,000-column synthetic alignment with the short internal-edge fidelity equal to 49/50.

    python3 -B checks/baseml_demo.py /path/to/baseml /path/to/new-output-dir

The BASEML 4.10.10 replay uses commit `4c7902fe972737ef5e80bb18f159a6e6acace3d3`. The historical replay uses PAML 1.2 commit `0c9b4d1b5512efd973eccfad16e896902cb96032`. For GCC, remove the leading `static` qualifier from the definitions of `SeqDistance` and `ancestor` in `treesub.c` and compile `baseml.c`, `tools.c` and `eigen.c` with `-std=gnu89 -fcommon -O2 -lm`. Pass `--legacy-1-2` when invoking the Python demonstration with PAML 1.2.
