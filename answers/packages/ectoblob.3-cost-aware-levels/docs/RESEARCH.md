# Source and test conventions

[Rhodes, Allman, Ané and Baños](https://doi.org/10.64898/2026.05.28.728501), May 31, 2026 preprint, Algorithm 7.1 on p. 18, first contract edges with combined star scores strictly greater than beta. Tree-level T1 scores use the resolved quartet panel on the current tree. The contraction path may recompute edge scores as the multipartitions change. The early rule uses the first non-rejection. The late rule uses the state after the last rejection. With no rejection the implementation here selects the initial post-star state. The question on p. 21 after Theorem 8.2 asks how taxon counts, multiplicity and asymmetric costs should affect the choice of decreasing levels.

The optimization is conditional on valid scores and deterministic paths. For a particular calibration model the number of tests and their dependence enter through these scores. Lemma 6.1 requires an upper bound away from one for its small-score estimate with Cauchy combinations. The consistency-envelope discussion in the [manuscript](paper.pdf) makes its rate assumptions explicit. [Mitchell, Allman and Rhodes](https://doi.org/10.1214/19-EJS1576) study calibration near boundaries and singularities. [verify.py](../checks/verify.py) uses exact Pearson and Bonferroni count tests on the quartet example, separate from the likelihood-ratio approximations. [empirical.py](../checks/empirical.py) draws independent simulation records from the same finite laws and evaluates the fitted schedule by exact population summation.

## MSCquartets 3.3

The [pinned release](https://github.com/cran/MSCquartets/blob/0b3cfb335de347e9268491c56d0a14631cacffa0/DESCRIPTION) stores a pre-star diagnostic score and scans from the beginning of the list. The early selector uses strict acceptance. Line references refer to [R/ECToBlob.R](https://github.com/cran/MSCquartets/blob/0b3cfb335de347e9268491c56d0a14631cacffa0/R/ECToBlob.R).

| Variant | Diagnostic row | Post-star row | Index selection |
| --- | --- | --- | --- |
| bi | 676 | 834 | 1066–1070 |
| quad | 1399 | 1526 | 1760–1764 |
| mul | 2084 | 2265 | 2568–2572 |

[replay_selector.R](../checks/replay_selector.R) verifies the source digest, parses the function bodies and evaluates the actual list assignments and index expressions with controlled inputs. On R 4.6.2, the diagnostic score above alpha yields indices (1,1), equality yields (2,1), and a diagnostic score below alpha yields (2,2), with post-star score one. This check concerns the selector only. In particular the mul variant collapses zero-length edges at line 2190 and iterates over `1:length(internalEdges)` at line 2209. When that vector is empty, the loop range is `1:0`, so list creation cannot be assumed to succeed.

With a local copy of the pinned source, run the following commands from the package directory.

```sh
python -B checks/verify.py /path/to/ECToBlob.R
Rscript --vanilla checks/replay_selector.R /path/to/ECToBlob.R
```

The R check requires `tools::sha256sum`. The expected source SHA-256 is `db11468fa4c5d7da8c226a4968e936ca2c4dd90163e87232f47df6b23ec8a1b1`.
