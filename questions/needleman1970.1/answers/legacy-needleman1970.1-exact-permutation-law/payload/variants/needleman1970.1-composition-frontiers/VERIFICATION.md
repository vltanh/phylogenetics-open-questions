# Verification receipt

- Independently evaluated original necessary paths via recursive maximization over all legal successors: 5,580 score comparisons; 1,800 affine histogram comparisons, including zero and asymmetric affine penalties, passed. The free-gap row and affine implementation were both compared to that reference where applicable.
- Additional exact checks: 1,800 full-archive histogram comparisons and 600 free-gap histogram comparisons against the same reference; one nonlinear directional gap case with negative rational cell weights passed.
- Both-shuffled finite comparison passed for the affine implementation.
- Checked the files retrieved from the PR branch: five Challenge theorem signatures exactly equal those in Solution; the library is identical to Solution after namespace substitution; five intentional Challenge holes and zero sorry/admit tokens in Solution; Comparator lists the same five targets.
- All changed files before this receipt were under the single question directory.
- The independent computations test finite examples, not a proof of the general theorem. The mathematical arguments are in docs/paper.tex.
- Lean v4.37.0-rc1 at Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` built the library, Challenge and Solution. All five shipped and configured axiom audit targets passed with dependencies limited to `propext`, `Quot.sound` and `Classical.choice`.
- The registry metadata passed v0.4 schema validation and all four pages of the rendered manuscript were inspected. Comparator, NanoDa and Palomar submission remain pending. The manuscript supplies the proof of the path interpretation and state-count complexity corollaries.
