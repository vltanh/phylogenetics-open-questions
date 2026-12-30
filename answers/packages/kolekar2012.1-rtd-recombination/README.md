# Detecting mosaics with local return-time profiles

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formalization map](docs/FORMALIZATION.md) · [Verification](checks/VERIFICATION.md) · [Local checks](SUBMISSION.md)

**Claimed** as a theoretical answer to [kolekar2012.1](../../../questions/kolekar2012.1.json). The detector compares each ordered query fragment with source templates using greedy word return times. It charges for each label change and tests the gain over the best pure source. The fitted path allows a query to have different sources in different regions.

The [matching convention](docs/SOURCE_AUDIT.md) uses non-overlapping word occurrences. Gaps exclude the matched letters. A complete global profile stores every word's gap multiset up to a length bound. On alternating runs it determines the separator length and run multiset, and for word bounds at least two it determines both endpoints. Interior permutations can be invisible.

For a positive word bound `K` and a history of length `m`, the same pair of parents yields `2^m` distinct tile strings with identical global profiles. One local mean per slot determines all labels. With suitable windows and a panel containing the repeated C word of any fixed length through `K`, a nonnegative switch penalty below `K²/2` gives exact recovery. Positive gain is equivalent to a switch on this family. The guarantee covers both the mean and variance features and the original mean and standard deviation features.

For general losses, margin assumptions control detection, label errors and the sum of breakpoint displacements. Under exchangeable whole-string null scores the upper rank controls false positives. A separate labelled calibration sample with exchangeable true regrets gives a confidence set for the full path. With at most `e` arbitrary local calling errors, a minimum run length of `2e+1` identifies the source order and allows localization within `e` slots. Both bounds are sharp.

These conclusions concern finite strings with specified sources and observation assumptions. A fitted change of label alone cannot establish biological recombination. The manuscript makes no claim of empirical accuracy on bacterial data.

## A literal example

From the package root, the following example uses the synthetic family in the paper. Slots are numbered from zero. The second slot begins at a change of source. Its local window starts one letter before the cut.

```sh
PYTHONPATH=src python3 -B - <<'PY'
from local_rtd import boundaries, code, costs, fit, templates, windows

query = code(5, (0, 1))
losses = costs(windows(5, query), templates(5), ("C",))
result = fit(losses, penalty=4)
assert result.path == (0, 1)
assert boundaries(result.path) == (1,)
assert result.gain == 21
PY
```

[local_rtd.py](src/local_rtd.py) implements exact rational fitting, regret, rank calibration, label masks and bounded error localization. [rtd_mosaic.py](src/rtd_mosaic.py) computes the complementary prefix and suffix scan. The mathematical review is AI assisted. Lean, verified Con-Ron and NanoDa check the formal statements.
