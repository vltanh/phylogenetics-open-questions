# Fast linked parsimony with one recombination

For [althaus2008.2](https://doi.org/10.1007/978-3-540-68552-4_21), a minimum spanning tree on the taxon rows gives a polynomial heuristic with a worst-case score ratio of \(2(1-1/n)\). The two displays of any competing network admit a common cyclic order. The cost of that tour bounds the spanning-tree weight even when the competing history switches parents.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Source and scope](SOURCE_AUDIT.md) · [Verification](VERIFICATION.md)

The [C++ search](checks/linked_search.cpp) tries directed cuts of a greedy tree. Each trial preserves the original insertion edge as one possible parent. The other parent can be anywhere else on the backbone. A lookup table accelerates exact scoring in site order. The search takes \(O(n^2(L+1))\) operations for fixed alphabet, with \(L\) the alignment length. The [Python search](checks/linked_dp.py) returns a global optimum via paired Fitch profiles. It keeps a representative of every distinct full row and pads to four labels. Its exponential factor depends on the retained rows and the distinct nonconstant column patterns.

## Run the polynomial search

From the package root, build in a new working directory with a C++20 compiler. The example uses quartet patterns \(P,Q,P,Q\) with switch penalty \(1/4\).

~~~sh
mkdir -p "$HOME/.local/state/agent-scratch"
work=$(mktemp -d -p "$HOME/.local/state/agent-scratch")
g++ -O3 -std=c++20 checks/linked_search.cpp -o "$work/linked_search"
"$work/linked_search" <<'INPUT'
4 4 1 4
0 0 0 0
0 1 0 1
1 0 1 0
1 1 1 1
INPUT
~~~

The header is `n L a b` with switch penalty \(a/b\), \(a\ge0\) and \(b>0\). Supply the rows in label order with space-separated integers from 0 to 63. The solver accepts empty alignments. It rejects instances outside its checked integer range.

The example has score \(19/4\). The JSON output uses `value/den` for the score and reports `mst` and `seed` in unscaled mutation units. The common-tour lower certificate is \(m\,\mathrm{mst}/(2(m-1))\), where \(m\) is the reported `retained` size. By default the search retains every label. The string `history` contains the sites' parent choices. In `red` and `blue`, integer tips are zero-based and a list of children denotes a binary join. The recombinant is `red`. In `blue` the tags are \(n,n+1\). Replace the active tag by `red`, remove the other and suppress unary vertices to obtain a display.

| Option | Meaning |
| --- | --- |
| `--collapse` | Search a representative per row, padding to four taxa. Restore the full labels in the output. The time bound for the default cut search is \(O((n+m^2)(L+1))\) and the score factor is \(2(1-1/m)\). Available outside benchmark mode. |
| `--cuts k` | Examine the first positive \(k\) eligible cuts or all available cuts if fewer. |
| `--all-pairs` | Allow any distinct pair of edges on each chosen backbone. This can add a quadratic pair scan per cut. |
| `--width t` | Use block width \(1\le t\le10\). The automatic width uses the initial edge bound and the same limits. |
| `--bench r` | Time direct and blocked calls on the row-zero cut using an odd positive repetition count. Check each pair for equality. |
| `--stride s` | In the benchmark, visit every \(s\)-th unordered pair from the first. |

## Run the exact search

Pass columns to `solve` in site order. Each contains one hashable state per taxon. Use nonnegative integers or `Fraction` values for the switch cost.

~~~sh
PYTHONPATH=checks python3 -B - <<'PY'
from fractions import Fraction
from linked_dp import solve
p = (0, 0, 1, 1)
q = (0, 1, 0, 1)
value, red, blue, history = solve(4, (p, q) * 500, Fraction(1, 4))
assert value == Fraction(4999, 4)
print(value, red, blue, len(history))
PY
~~~

A column state renaming preserves both display costs. The table shares a profile across nonconsecutive occurrences while keeping their order for the dynamic program. The search can be expensive when many genuinely different rows and patterns remain.

## Evidence

The [checks](checks/verify.py) compare explicit topology enumeration and independent display scoring with the profile solver. The [benchmark](checks/benchmark.py) uses heterogeneous symbolic matrices. Its timing baseline implements the recurrence of Althaus and Naujoks on the same candidate pairs. It does not measure total runtime of their pruned program.

[Lean results](lean/LinkedPattern/Main.lean) · [Challenge](lean/palomar/LinkedPattern/Challenge.lean) · [Solution](lean/palomar/LinkedPattern/Solution.lean) · [Comparator](lean/palomar/LinkedPattern/comparator.json) · [Metadata](lean/palomar/LinkedPattern/formalization.yaml) · [Source archive](submission/palomar-submission.tar.gz) · [Checksum](submission/SHA256SUMS)

Ernst Althaus and Rouven Naujoks posed the speed question and developed the source model. The-Anh Vu-Le directed the work. OpenAI Codex assisted with the mathematics, proofs, manuscript and executable checks.
