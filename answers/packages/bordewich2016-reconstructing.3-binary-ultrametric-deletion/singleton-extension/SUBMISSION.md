# Palomar handoff: partial formalization of the singleton extension

This package formalizes three finite bad-triple and hitting-set theorems. The paper gives the positive binary support-tree and tree construction proofs.

Lean/Mathlib: v4.37.0-rc1. From `lean/` run `lake exe cache get`, `lake build`, and in a fresh trusted environment `lake comparator --config palomar/comparator.json`. Challenge imports only Mathlib and contains exactly three intentional `sorry` theorem holes. Solution imports `SingletonObstructions` and has none.

The pinned Lean build and local axiom audit passed for all three targets. Comparator and NanoDa validation are pending.
