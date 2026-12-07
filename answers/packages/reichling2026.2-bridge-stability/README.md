# Bridge and reticulation annotations lost by leaf-path counts

Two stack-free strongly reticulation-visible networks on three leaves have equal ordinary μ-vectors at every vertex. The profile `(2,2,0)` belongs to a bridge node and to a reticulation stable for leaves `a` and `b` in just one network. Both annotations are determined on one or two leaves. Independent copies give exponential ambiguity, including among networks with the same degree histogram. Supplying the reticulation profiles gives a polynomial recovery algorithm.

[Manuscript](docs/paper.pdf) · [Review and Lean coverage](docs/REPORT.md)

Run the Python checks with the standard library.

```sh
python3 -B checks/verify.py
```

Run the Lean proofs of the three-leaf counterexample.

```sh
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```
