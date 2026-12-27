# Exact completion of galled trees and hardness with one gall

[Question gusfield2004-optimal.5](../../../questions/gusfield2004-optimal.5.json) asks how to handle missing entries in ordered binary samples.

For independent missing bits in ordered haploid samples, deciding whether a galled completion exists is NP-complete, even with a given ancestor, one allowed gall and a specified crossover. The same reduction permits a free ancestor. With a fixed root the possible-conflict components separate minimum-gall optimization. After compressing dominated consecutive sites and projected rows, the search takes polynomial time times $1+\sum_B 2^{d_B}$, where $d_B$ counts the remaining missing bits in block $B$.

The [paper](docs/paper.pdf) gives the reduction and a minimum-gall completion algorithm. The [proof map](docs/FORMALIZATION.md) explains the matrix formulation. See the [source check](RESEARCH.md), [manuscript](docs/paper.tex), [Lean package](lean/README.md), [solver](local_completion.py) and [reproduction checks](checks/verify.py).

## Use

`solve(rows, root)` accepts equal-width strings over `01?` and a known binary root. It defaults to an all-zero ancestor. It returns the optimum and the completed rows in sample order, or `None` if no completion works. Apply the complete-data constructor to those rows to obtain a network. The hardness proof permits an unknown ancestor as well.

```python
from local_completion import solve

assert solve(["01", "10", "11", "?1"])[0] == 1
assert solve(["000", "010", "101", "111"]) is None
```

## Reproduce

Run these commands from the package with Python 3.10 or later, the pinned toolchain and the external Comparator kernels.

```sh
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/comparator.py
python3 -B checks/build_archive.py --check
sha256sum -c palomar-source.zip.sha256
```

The [source archive](palomar-source.zip) contains the code, paper and checks. The [manifest](MANIFEST.sha256) covers the distributed package. Verification of the extracted payload uses the build, Comparator and matrix checks above.
