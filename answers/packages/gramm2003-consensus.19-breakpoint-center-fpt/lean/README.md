# Breakpoint Center Lean project

Run `lake update`, `lake exe cache get`, and `lake build` from this directory.
The project builds with its pinned Lean toolchain and Mathlib revision. The six
finite-set theorems in `BreakpointCenter.Solution` depend only on `propext`,
`Classical.choice`, and `Quot.sound`. The separate Challenge module contains
the intended theorem placeholders.

The graph construction, full algorithm, and runtime are proved in the
[manuscript](../docs/paper.md). Comparator and NanoDa replay of the
[configuration](palomar/BreakpointCenter/comparator.json) remain pending.
