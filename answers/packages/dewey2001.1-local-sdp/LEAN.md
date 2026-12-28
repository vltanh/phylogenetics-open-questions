# Lean scope

[Main.lean](lean/DeweyLocalSDP/Main.lean) proves the exact path-family membership criterion and both last-step recurrences. It proves the choice of a branch at least as large as the current mean, existence and weight guarantee of traceback, and selection of a maximum eligible endpoint under the optional strict threshold.

For the fast recurrence, Lean verifies the predecessor-sum convolution identity, the row-split contribution identity, and the sum of multiplication costs over the row splits. The direct finite arithmetic budget is also checked. The [manuscript](docs/paper.pdf) combines these ingredients into asymptotic bounds parameterized by polynomial multiplication cost. The reference uses an exact schoolbook multiplier for checking the schedule. The [proof map](docs/paper_routes.tsv) links each statement to the manuscript.

From `lean/`, run the pinned toolchain.

```sh
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/DeweyLocalSDP/comparator.json
```

The standalone archive contains the manuscript, Lean source and pinned dependency manifest. Verify the extracted manifest with `sha256sum -c SHA256SUMS`. From the package root, run `python3 checks/verify.py` and `python3 checks/independent.py`.
