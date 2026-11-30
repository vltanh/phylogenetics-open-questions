# Verification receipt

- Independently evaluated original necessary paths via recursive maximization over all legal successors: 5,580 score comparisons; 1,800 affine histogram comparisons, including zero and asymmetric affine penalties, passed. The free-gap row and affine implementation were both compared to that reference where applicable.
- Additional exact checks: 1,800 full-archive histogram comparisons and 600 free-gap histogram comparisons against the same reference; one nonlinear directional gap case with negative rational cell weights passed.
- Both-shuffled finite comparison passed for the affine implementation.
- Checked the files retrieved from the PR branch: five Challenge theorem signatures exactly equal those in Solution; the library is identical to Solution after namespace substitution; five intentional Challenge holes and zero sorry/admit tokens in Solution; Comparator lists the same five targets.
- All changed files before this receipt were under the single question directory.
- The independent computations test finite examples, not a proof of the general theorem. The mathematical arguments are in docs/paper.tex.
- No Lean elaboration, kernel verification, Comparator, NanoDa, registry schema validation or Palomar submission was performed. The path interpretation and state-count complexity corollaries are proved in the manuscript and are not separately mechanized. Source-only TeX draft; no rendered paper reviewed.
