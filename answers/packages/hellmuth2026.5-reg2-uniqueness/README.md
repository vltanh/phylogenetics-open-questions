# When sparse LCA comparisons determine the 2-regularization

The [manuscript](docs/paper.pdf) addresses the question in [Hellmuth, Lindeberg and Moulton, Section 8](https://arxiv.org/abs/2606.16963v1). The input specifies the leaf labels and every observed ancestor comparison between defined pairwise LCAs sharing one leaf. The criterion decides whether all DAGs realizing exactly those observations have the same 2-regularization. A feasible additional pair or a feasible one-leaf cluster expansion gives an ambiguity witness.

The Python implementation uses the standard library. The first example has a unique regularization with an undefined LCA. The second admits distinct regularizations with the same support.

```sh
python3 code/identify.py examples/unique-undefined.json
python3 code/identify.py examples/ambiguous-membership.json
python3 checks/verify.py
```

A unique answer includes its Hasse DAG and a realizing DAG. An ambiguous answer includes an alternative regularization and a DAG that realizes it. A forced but unlisted comparison certifies inconsistent input.

The [review](docs/REPORT.md) gives the source, mathematical and computational scope. The [Lean package](lean/Regularization/Verified.lean) proves the exact cluster-table criterion and the least table construction. The manuscript supplies the correspondence between tables and DAGs.

```sh
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```
