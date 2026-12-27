# Local comparison

Run these commands at the extracted archive root.

```sh
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/AllOrders/comparator.json
lake comparator --config=palomar/TripleGain/comparator.json
```

Lean represents rooted trees by laminar families, positive internal support and nonnegative pendants. The all-order targets prove the cut formula and exact sign tests for weight, weak and topological lassos. With observations present they prove that corralling implies weight uniqueness and topology implies strong lassoing. Lean checks the triple forest certificates, literal base examples and padding with an injective calibration map. The graph interpretation, cycle classification, calibration basis existence and algorithmic complexity are manuscript arguments.
