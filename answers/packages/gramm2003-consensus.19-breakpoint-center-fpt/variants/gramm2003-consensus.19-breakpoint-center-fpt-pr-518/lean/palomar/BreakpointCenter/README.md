# Breakpoint Center formalization

Challenge and Solution expose the same nine theorem statements. Challenge
contains the intended placeholders. The Solution theorems compile and
depend only on `propext`, `Classical.choice`, and `Quot.sound`. They cover
finite-set search given an exact completion oracle and signed rank
compression. The [paper](../../../docs/paper.tex) proves the routing
correspondence, unsigned compression, and runtime bounds.

From the Lean project root, run `lake build` and
`lake env lean palomar/BreakpointCenter/Audit.lean`. Comparator and NanoDa
replay of [comparator.json](comparator.json) remain pending.
