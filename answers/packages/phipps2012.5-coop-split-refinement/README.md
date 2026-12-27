# When Algorithm A2 cannot be refined to a split network

**Claimed. AI reviewed and Lean verified.** The answer to [Phipps and Bereg's question in Section 6](https://doi.org/10.1109/TCBB.2011.109) is negative for the subdivision operation in Section 5. A permitted greedy run on twelve taxa yields a circularly ordered outer-planar network. Along its internal path `0, u, v, p` the only edges incident to `u` or `v` carry split `c`. Removing that split separates both vertices from all leaves under every subdivision order. This violates the authors' cut condition before slopes are chosen. Suitable edge lengths force the failure even under relabelling within the original edge budgets.

The run misses a taxon distance. A separate seven-taxon core realizes every input distance for all positive split weights. Every walk from a partition vertex to one taxon repeats a label after subdivision, even though the core admits a plane parallel-edge drawing with the prescribed cuts. With positive weights and a side assignment, any vertex-minimal realization satisfies the cuts for every order. Whether all **metric-realizing** A2 outputs admit the weaker cut and drawing refinement remains open here. The results concern the printed choices of A2. They do not identify the choices of its Java implementation.

* [Paper and diagram](docs/paper.pdf), [TeX](docs/paper.tex) and [source conventions](SOURCE_AUDIT.md)
* [Proof map](docs/FORMALIZATION.md), [Lean library](lean/CoopSplitRefinement.lean) and [executable checks](checks/verify.py)
* [Challenge](lean/palomar/CoopSplitRefinement/Challenge.lean), [Solution](lean/palomar/CoopSplitRefinement/Solution.lean), [Comparator](lean/palomar/CoopSplitRefinement/comparator.json) and [metadata](lean/palomar/CoopSplitRefinement/formalization.yaml)
* [Verification](VERIFICATION.md), [standalone source archive](submission/palomar-submission.tar.gz), [checksum](submission/SHA256SUMS) and [license](lean/LICENSE)

## Reproduce the result

Run these commands in the package root with Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain).

```sh
python3 -B checks/verify.py
(cd lean && lake build && lake env lean -DwarningAsError=true scripts/Audit.lean)
python3 -B checks/check_routes.py
python3 -B checks/catalogue.py
python3 -B checks/comparator.py
python3 -B checks/package_submission.py --check
```

The [nested-call replay](checks/cascade.py) constructs the polygons from the gap pairs. It enumerates smaller partitions, tests successive face merges and checks every subdivision order of the resulting graph. The [drawing test](checks/choices.py) compares a Boolean conflict test with direct segment tests on complete selections.

Paul Phipps and Sergey Bereg posed the question. The-Anh Vu-Le directed the research and formalization with OpenAI Codex assistance.
