# Exact quartet recovery by QFM on small trees

Partial answer to [warnow2017.12](../../../questions/warnow2017.12.json). The input contains every quartet displayed by an unrooted binary tree. The algorithm uses the published gain, tie and no-improvement rules. The analysis permits every feasible initialization above four leaves, including the frequency-ordered starts.

| Input | Result | Evidence |
|---|---|---|
| Three to five leaves, arbitrary positive integer product masses | Every run recovers the tree | Lean |
| Total mass at most six, at least three leaves | Every run recovers the tree | Lean |
| Total mass at most 18, at least three leaves | Every run recovers the tree | External enumeration and Lean reduction |
| Unit masses on three to nineteen leaves | Every run recovers the tree | External enumeration and Lean reduction |
| Weighted input of mass 94 | A legal sorted initialization admits an incorrect first split | Direct Python certificate |

The mass 94 input violates a necessary condition for any weighted descendant of unit input. It leaves unrestricted unweighted recovery open. The [manuscript](docs/paper.pdf), [TeX](docs/paper.tex) and [proof map](docs/REPORT.md) explain the condition and the limits of the formal verification.

## Reproduction

Run these commands from the package directory with Python 3.10 or later, a C++17 compiler and the pinned Lean toolchain.

```sh
sha256sum -c MANIFEST.sha256
python3 checks/package.py
python3 checks/verify.py
python3 lean/scripts/sync.py --check
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 checks/comparator.py
```

The [archive](palomar-qfm-exact.tar.gz) contains the standalone Lean project. The [verification script](checks/verify.py) compares the manuscript table to the saved output, checks the weighted example, and compares directly classified scores with the transformed search through total 12. Use `--quick` for a comparison through total nine or `--full` for the full saved enumerations. Only the [Challenge](lean/palomar/QfmExact/Challenge.lean) uses proof placeholders. The [Solution](lean/palomar/QfmExact/Solution.lean), [Comparator configuration](lean/palomar/QfmExact/comparator.json) and [metadata](lean/palomar/QfmExact/formalization.yaml) describe the formal targets.

See the [source guide](docs/PRIOR_WORK.md) and [credits](docs/CREDITS.md).
