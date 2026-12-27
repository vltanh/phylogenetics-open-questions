# Sources and experiments

[Willson and Warnow](https://doi.org/10.1093/bioinformatics/btag245) specify the strict comparison in Algorithm 1, the fixed constraint and support rule in Section 5.4, and the question in Section 6. The objective counts copies of retained quartets displayed by a network. The [filter implementation](https://github.com/jsdoublel/camus/blob/v1.0.2/internal/prep/quartetfilter.go) uses mode 2 for the restrictive test. The [preprocessor](https://github.com/jsdoublel/camus/blob/v1.0.2/internal/prep/preprocess.go) removes the constraint tree's own quartets from the optimization.

[Allman, Baños and Rhodes](https://doi.org/10.1186/s13015-019-0159-2) describe the network multispecies coalescent and the quartet concordance factors in Proposition 9. For the single lineage entering the hybrid node, the displayed-tree mixture follows by conditioning on its parent choice as in [Baños, Lemma 10](https://arxiv.org/pdf/1711.10545#page=21). The coalescent calculation uses population time in units of mean pairwise coalescence time.

[ASTRAL-II](https://doi.org/10.1093/bioinformatics/btv234) Section 5.5 and [ASTRAL-III](https://doi.org/10.1186/s12859-018-2129-y) RQ1 study support contraction for species trees. [Zhang and Mirarab](https://doi.org/10.1093/molbev/msac215) Theorem 1 addresses weighting under gene tree error. Here both the ranking and the comparison of the less frequent resolutions matter.

## Matched quartet inputs

Run `python3 -B checks/verify.py` from the package directory. The checker computes the table with exact fractions and checks the recurrence by direct enumeration at small sample size. The columns are the full and collapsed probabilities at $k=100$, followed by those at $k=500$.

Use `python3 -B checks/verify.py --camus /path/to/camus` to run the matched inputs on [CAMUS v1.0.2](https://github.com/jsdoublel/camus/releases/tag/v1.0.2). The Linux amd64 binary has SHA-256 `9fd8d6b2a1e1a65775498c95021bdcfff5a31ae66bc28b6bb73c91dd7f269645`. The experiment uses a rooted constraint tree and unrooted gene trees with one internal edge, with support 1 or 0.55. The runs use `-n 1 -q 2 -t 0.5` with `-s 0` or `-s 0.75`. The output gives the mixture parameter, family sample size, cutoff, raw gain and final extended Newick. The particular edge chosen in a tie is immaterial to the test.

The table averages over independent families. The software inputs have deterministic multiplicities that realize the exact channel frequencies. These do not sample loci from the avian study.

## Paired fits from simulated DNA

[FastTree](https://doi.org/10.1371/journal.pone.0009490) supplies estimated gene trees with SH-like local support. The inputs follow the genealogy and sequence models in Section 5 of the manuscript. The simulations use an oracle constraint. These datasets are independent of the CAMUS paper's simulations. The software treats missing support as exempt from collapse. See [Gotree](https://github.com/evolbioinfo/gotree/blob/v0.4.5/tree/tree.go#L999-L1009).

`python3 -B checks/experiment.py` reads [the paired results](../checks/pairs.csv), resolves both incoming edges in the recorded networks, checks the softwired cluster losses and prints the table. The first fields give ten times the population spacing, ten times the minor inheritance probability and the length of the alignment. Subsequent entries are total errors before and after collapse, exact fits before and after collapse, then strict improvements and deteriorations that hold across all tie choices.

For a replay use Python 3.14 and the Linux amd64 CAMUS binary identified above. Compile [FastTree.c](https://github.com/morgannprice/fasttree/blob/b6fda79241c7f87198da80e70d3e63de9fc8f9f7/FastTree.c) from the pinned source with SHA-256 `03ba3569ed972749eaae689bf737bcc3bd645deecfd0442ad8d1dd59fa80c581`. The recorded run used Python 3.14.10, GCC 16.2.1 and FastTree 2.2.1 in double precision. Run the commands from the package directory, substituting local paths and a fresh working directory.

```sh
gcc -O3 -o /path/to/FastTree /path/to/FastTree.c -lm
python3 -B checks/experiment.py --fasttree /path/to/FastTree \
  --camus /path/to/camus --work /path/to/fresh/directory --jobs 4
```

The seed starts at 15390000 and advances in lexicographic order of the parameter grid and zero-based replicate. It initializes the Python generator and FastTree for the corresponding batch of loci. The SHA-256 column hashes the exact FastTree output, including branch lengths. Differences in numerical libraries or compiler settings can change a hash. CAMUS uses one process (`-n 1`), restrictive mode (`-q 2`), threshold 0.5 and support cutoff 0 or 0.75. Use the one-edge row if the score improves and the constraint row otherwise.

The replay checks both the recorded and regenerated placements and gains against all legal alternatives. It checks the minimum and maximum loss over ties and the hashes of the estimated trees. Different tied choices can change an individual recorded loss. The [Lean input](../lean/CamusCollapse/ExperimentData.lean) records extra clades as masks with bits in the order `ABCDEFGHO`, starting with bit zero for A. For the witness seeds, the replay reconstructs the entire candidate table and compares it to the literal Lean data. The optimizer and simulation code run outside Lean.
