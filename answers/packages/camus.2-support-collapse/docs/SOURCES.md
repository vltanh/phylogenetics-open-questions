# Sources and experiments

[Willson and Warnow](https://doi.org/10.1093/bioinformatics/btag245) specify the strict comparison in Algorithm 1, the fixed constraint and support rule in Section 5.4, and the question in Section 6. The objective counts copies of retained quartets displayed by a network. The [filter implementation](https://github.com/jsdoublel/camus/blob/v1.0.2/internal/prep/quartetfilter.go) uses mode 2 for the restrictive test. The [preprocessor](https://github.com/jsdoublel/camus/blob/v1.0.2/internal/prep/preprocess.go) removes the constraint tree's own quartets from the optimization.

[Allman, Baños and Rhodes](https://doi.org/10.1186/s13015-019-0159-2) describe the network multispecies coalescent and the quartet concordance factors in Proposition 9. The single lineage entering the hybrid node permits conditioning on its parent choice. The coalescent calculation uses population time in units of mean pairwise coalescence time.

[ASTRAL-II](https://doi.org/10.1093/bioinformatics/btv234) Section 5.5 and [ASTRAL-III](https://doi.org/10.1186/s12859-018-2129-y) RQ1 study support contraction for species trees. [Zhang and Mirarab](https://doi.org/10.1093/molbev/msac215) Theorem 1 addresses weighting under gene tree error. Here both the ranking and the comparison of the less frequent resolutions matter.

## Reproduction

Run `python3 -B checks/verify.py` from the package directory. The checker computes the table with exact fractions and checks the recurrence by direct enumeration at small sample size. The columns are the full and collapsed probabilities at $k=100$, followed by those at $k=500$.

Use `python3 -B checks/verify.py --camus /path/to/camus` to run the matched inputs on [CAMUS v1.0.2](https://github.com/jsdoublel/camus/releases/tag/v1.0.2). The Linux amd64 binary has SHA-256 `9fd8d6b2a1e1a65775498c95021bdcfff5a31ae66bc28b6bb73c91dd7f269645`. The experiment uses a rooted constraint tree and unrooted gene trees with one internal edge, with support 1 or 0.55. The runs use `-n 1 -q 2 -t 0.5` with `-s 0` or `-s 0.75`. The output gives the mixture parameter, family sample size, cutoff, raw gain and final extended Newick. The particular edge chosen in a tie is immaterial to the test.

The table averages over independent families. The software inputs have deterministic multiplicities that realize the exact channel frequencies. These do not sample loci from the avian study.
