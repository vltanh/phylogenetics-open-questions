# Pairwise homology counts and certified quartet margins for alignment evaluation

This is a partial answer to [warnow2013.7](../../../questions/warnow2013.7.json). The [paper](docs/paper.pdf) shows why recovering nearly all true homologies can still give a poor tree. On the same independent sample from a uniform equal-input model, order-preserving alignments can have identical homology confusion counts for every taxon pair and the same high total-column recall. Corrected distances can converge to the true tree metric in one case and a metric sharing no internal splits with the truth in the other.

A reference-based diagnostic bounds the fraction of missing true splits for any proposed tree. A strict quartet comparison against a single rival can certify a separating edge. A split is certified if each pair of cuts of its opposing sides has a crossing quartet witness. The resulting bound holds simultaneously for trees chosen using the data. A tighter bound need not indicate lower realized error at a given sample size.

The reference must encode true homologies. For every taxon pair the retained comparisons must be independent with the specified equal-input mismatch probability, conditionally on a fixed mask when applicable. Comparisons across pairs can be dependent. Performance on the original guide-tree experiments, calibration without a reliable reference and extensions to likelihood inference remain open.

## Running the diagnostic

~~~sh
python3 code/diagnostic.py data.json --states 4 --delta 0.05 --center reference --cover cuts
~~~

In the JSON input, `reference` and `estimate` each map the same taxon names to aligned strings. Use `-` for gaps. Each ungapped sequence must agree between the alignments. The `splits` field lists one side of each proposed internal split as an array of taxon names. Splits must be compatible. The program identifies complementary orientations of a split.

* `--center estimate` (default) widens the estimate's mismatch intervals by the observed pairwise matching error. `--center reference` uses the tighter reference intervals directly. Missing comparisons give the full correlation interval.
* `--cover star` (default) checks stars on the opposing sides. `--cover trees` tests connectivity of edges with connected partner graphs. `--cover cuts` checks the full criterion and may take exponential time in the size of the smaller side.
* `--delta` accepts a decimal or fraction. For repeated evaluations, specify the same overall budget and give each predetermined look its own positive integer `--look r`. The allocated budget is $\delta/[r(r+1)]$.

The output includes `certified_splits` and a normalized false-negative upper bound. `false_negative_exact` is the exact fraction for the bound. Numeric bounds round upward. The denominator assumes a binary true tree on the common taxon set.

## Verification

~~~sh
sha256sum -c MANIFEST.sha256
python3 checks/package.py
PYTHONDONTWRITEBYTECODE=1 python3 checks/verify.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 checks/comparator.py
~~~

The [standalone Lean archive](submission.zip) contains the library, challenge, solution and verification scripts. See the [proof map](docs/FORMALIZATION.md), [Lean statements](lean/AlignmentMargins/Main.lean), [Comparator configuration](lean/palomar/AlignmentMargins/comparator.json), [TeX source](docs/paper.tex) and [source guide](docs/SOURCES.md).
