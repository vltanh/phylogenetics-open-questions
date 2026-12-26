# A near-linear conservative supertree from equal taxon coverage

The rule returns an unrooted tree on the union of the source leaves. It is invariant under source reordering and equivariant under taxon renaming. On heterogeneous profiles it retains the witnessed splits with a side contained in an equal-coverage class seen with an outsider. A split is witnessed when at least one source sees both sides nontrivially and every such source displays its restriction. On common leaf sets the rule gives strict consensus.

The deterministic algorithm uses balanced dictionaries and takes \(O(M\log(M+1))\) time and \(O(M)\) words of space for total input size \(M\) with comparable labels. The Python reference uses built-in hash tables.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Primary sources and scope](docs/sources.md)
- [Implementation and split enumeration](checks/verify.py), [independent graph checks](checks/independent.py), and [reference output](checks/results.json)
- [Lean source](lean/CoverageSplits/Core.lean), [claim map](docs/CLAIM_MAP.md), and [standalone Lean archive](palomar-source.zip)

```sh
python3 -B checks/verify.py | diff -u checks/results.json -
python3 -B checks/independent.py
python3 -B checks/package.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/CoverageSplits/comparator.json
```
