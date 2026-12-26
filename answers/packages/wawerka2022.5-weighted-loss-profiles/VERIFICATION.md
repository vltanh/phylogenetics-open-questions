# Verification

The checker independently scores the chosen display using species paths, LCAs, duplications and loss events. It reconstructs Type I and II path counts and direct and bypass literals from prefix LCAs in the unfolded network. The fixtures include missing species, repeated gene labels, zero weights and nested reticulations. The formal results concern the finite tagged-host model. Graph transfer, implementation refinement and runtime bounds for the executable remain separate.

```sh
python3 checks/verify.py
python3 checks/check_sources.py
python3 checks/run.py checks/example.json
```

Run the Lean checks in the project directory.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/WeightedLoss/comparator.json
```

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
