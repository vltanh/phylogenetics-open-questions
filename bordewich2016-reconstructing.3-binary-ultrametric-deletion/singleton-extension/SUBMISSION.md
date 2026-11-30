# Palomar handoff: partial formalization of the singleton extension

This source package concerns three finite bad-triple/hitting-set theorems, not the entire new paper. The positive binary support-tree and tree construction results remain mathematical proofs only.

Lean/Mathlib: v4.37.0-rc1. From `lean/` run `lake exe cache get`, `lake build`, and in a fresh trusted environment `lake comparator --config palomar/comparator.json`. Challenge imports only Mathlib and contains exactly three intentional `sorry` theorem holes. Solution imports `SingletonObstructions` and has none.

A source scan and finite rational tests are not kernel proof verification. This is an uncompiled draft, no Comparator/NanoDa, no external Palomar submission. The main PR #460's original 39-target Palomar package remains unchanged.
