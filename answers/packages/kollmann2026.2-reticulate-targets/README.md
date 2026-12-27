# Cherry-picking covers of reticulation-bearing subnetworks

[Catalogue question `kollmann2026.2`](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions/kollmann2026.2.json) concerns the choice of reference network and the family of subnetworks to cover. The [paper](docs/paper.pdf) and [Lean development](lean/ReticulateTargets/) give an exact decision and minimization procedure for simple rooted binary networks of arbitrary level. The targets can be all subnetworks, all orchard subnetworks or all tree-child subnetworks, including those on proper leaf subsets. The row condition and the common-survivor requirement are independent choices.

For tree-child sequences with common survival, a finite cover exists exactly on trees. In any network with a hybrid, a singleton below a lowest hybrid cannot be covered in this sense.

The [full-family test](src/full.py) applies at every level. A reference of level greater than one displays a nontrivial subnetwork with no effective pick. Thus every subnetwork is orchard exactly at level at most one, which also characterizes references with only tree-child subnetworks. At level at most one the target families coincide. Ordinary covering by unrestricted minimal sequences is finite exactly when each gall arm has at most one interior vertex. Ordinary covering by tree-child sequences is finite exactly for trees and for networks whose sole gall is a root triangle. A failure has a two-leaf witness. In finite cases the block recursion gives the exact size, including for arbitrarily nested diamonds.

* [TeX manuscript](docs/paper.tex), [source review](SOURCE_AUDIT.md) and [proof map](docs/FORMALIZATION.md)
* [General solver](src/exact.py), [level-one constructions](src/network_targets.py) and [verification](VERIFICATION.md)
* [Challenge](lean/palomar/ReticulateTargets/Challenge.lean), [Solution](lean/palomar/ReticulateTargets/Solution.lean), [Comparator](lean/palomar/ReticulateTargets/comparator.json) and [metadata](lean/palomar/ReticulateTargets/formalization.yaml)
* [Standalone archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

## Examples

Run from the package root with Python 3.10 or later. The example compares a diamond with a triangle whose side attachment is that diamond.

```sh
PYTHONPATH=src python3 -B - <<'PY'
from exact import exact_cover, tcs_survival_obstruction
from level_one import Gall, to_network
from network_targets import optimal_portfolio, optimal_size

diamond = Gall(("a",), ("b",), "h")
d = to_network(diamond)
assert exact_cover(d, family="orchard").minimum == 3
assert exact_cover(d, family="tree_child", tree_child=True).missing is not None
assert tcs_survival_obstruction(d).root == "h"

n = to_network(Gall((diamond,), (), "z"))
assert optimal_size(n) == 3
assert optimal_size(n, survival=True) == 4
assert len(list(optimal_portfolio(n, survival=True))) == 4
PY
```

Use `network.arcs(root, children)` with distinct string identifiers for a general graph. `exact_cover` returns an optimal tuple of rows or an uncovered target in `missing`. Its search may be exponential. For all subnetworks, `full_value` returns the exact optimum or infinity. Above level one, `stuck_display` constructs a certificate by retaining the hybrid arcs and deleting the second leaf of an available pick in a component with distinct hybrids. For level-one references, `orchard_obstruction` and `tree_child_obstruction` test ordinary finiteness. On short arms, `common_covering_sequence` constructs a row for a supplied subnetwork and `optimal_portfolio` streams a minimum unrestricted cover. The ordinary construction uses tree-child rows whenever an ordinary tree-child cover exists.

Bálint Kollmann, Yukihiro Murakami and Takatora Suzuki posed the question. Under The-Anh Vu-Le’s direction, OpenAI Codex contributed the mathematical derivation, manuscript, formal proofs and computational checks. The graph routines and definitions share infrastructure with the [displayed-tree optimization package](https://github.com/vltanh/phylogenetics-open-questions/tree/af8b4811de7d20f4d97dac79c458def9c939ba43/answers/packages/kollmann2026.5-level-one-optimization).

[Apache-2.0](LICENSE)
