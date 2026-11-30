# Scaled isometric reconciliation with unknown roots

**Question:** `brejova2017.4`. **Status: Claimed (solved).**

This draft solves the unknown-global-scale problem for positive-length finite
gene and species trees when either or both roots are unknown. It describes
**all feasible scales and root positions**, and constructs the unique
reconciliation at each solution. Arbitrary tree sizes, nonbinary branching,
repeated gene-to-species assignments and missing species are supported.

The [paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex) follow the corrected
isometric-reconciliation model of
[Brejová et al. (2017)](https://doi.org/10.1186/s13015-017-0108-x), including
species stems and simultaneous events.

## Result

For fixed roots `q,r` and scale `α>0`, reconciliation exists exactly when:

1. `α dG(q,i) − dS(r,μ(i))` is the same **signed** constant `b` for every gene leaf;
2. `dS(μ(i),μ(j)) ≤ α dG(i,j)` for every pair of gene leaves.

The unique image of a gene point at depth `t` on leaf `i`'s ray is the point at
depth `αt−b` on species `μ(i)`'s ray. A stem of length `max(b,0)` suffices.
The proof starts with arbitrary ancestor-preserving maps in the necessity
direction; it does not assume an affine map or a valid reconciliation.

For roots in specified gene and species edges with coordinates `x,y`, put
`z=αx`. Every remaining constraint is linear in just **`(α,z,y)`**.
All leaf-pair inequalities reduce to the single root-independent threshold

`α ≥ max({0} ∪ {dS(μ(i),μ(j))/dG(i,j) : i≠j})`.

At most three independent equalities and six inequalities describe each cell.
There are `O(N²)` cells and an exact **`O(N³)` arithmetic algorithm** for total
input size `N`. The algorithm also returns the full union of feasible scale
intervals, with exact open/closed endpoint flags. No numerical LP tolerance is
used.

## Run the algorithm

Only Python's standard library is needed:

```sh
python tools/reconcile.py examples/two_edges.json
python tools/reconcile.py examples/duplicated_missing.json --output result.json
```

The JSON input contains `gene`, `species` and `leaf_map`. Each tree specifies:

- `edges`: triples `[vertex, vertex, length]`, with positive integer or rational
  string lengths, such as `"3/2"`; decimal strings are exact decimal rationals.
- `leaves`: a dictionary from leaf vertex IDs to unique leaf labels.
- Optional `root`: an existing internal vertex. Omit it to infer the root.

`leaf_map` assigns every gene leaf label to a species leaf label. Multiple
gene labels may map to one species. Unrepresented species remain in the tree.
An optional top-level `scale` fixes the multiplier. Singleton inputs are
regarded as already rooted. Suppress degree-two vertices except prescribed
roots. JSON floating-point numbers are rejected to avoid mistaking rounded
input for exact lengths.

The output contains every nonempty cell, its exact scale projection, a
coordinate witness per cell, and `first_reconciliation`, a full node map for
one solution. Cells use the variable order
`[α, z=αx, y]`; a halfspace is `coefficients·variables ≤ rhs`, or `< rhs` when
`strict` is true. Each node image is an exact vertex, edge coordinate or
species-stem coordinate.

`--all-maps` additionally materializes a full node map for every cell. This
expanded output can take `O(N⁴)` operations with the transparent path-walk
implementation; the default cell algorithm and one full witness have the cubic
bound. The bound counts arithmetic operations, not constant-cost arbitrary-size
integer bit operations.

Saved examples include [two edges](examples/two_edges_result.json), whose feasible
scales are exactly `[3/2,∞)`, and
[duplicated copies with missing species](examples/duplicated_missing_result.json).

## Proof and submission package

The source-reviewed **uncompiled** Lean development has 13 independent Palomar
targets. It constructs an actual quotient of leaf rays, proves the complete
criterion, uniqueness, finite stem and proper ancestry, then proves the exact
pair threshold and three-variable cell equivalence.

- [Prefix-tree definitions](lean/ScaledReconciliation/PrefixDefs.lean)
- [Complete geometric proof](lean/ScaledReconciliation/PrefixCriterion.lean)
- [Scalar definitions](lean/ScaledReconciliation/CellDefs.lean) and
  [cell proof](lean/ScaledReconciliation/Cells.lean)
- [Independent Challenge](lean/palomar/ScaledReconciliation/Challenge.lean),
  [Solution](lean/palomar/ScaledReconciliation/Solution.lean) and
  [official v0.4 metadata](lean/palomar/ScaledReconciliation/formalization.yaml)
- [Verification record](VERIFICATION.md), [research record](RESEARCH.md) and
  [Palomar instructions](PALOMAR.md)
- [Submission archive](submission.zip), [manifest](MANIFEST.sha256) and
  [checksum](submission.zip.sha256)

The numbered statements expose the actual prefix-tree and chart-height
definitions. The finite graph-to-ray representation and coverage by root
charts are proved in the paper. Parsing, complete program refinement,
Gaussian/Fourier–Motzkin code and runtime accounting are outside the Lean targets.
No Lean compilation, kernel check, executed axiom audit, Comparator, NanoDa run
or external Palomar submission is claimed.

## Verification

```sh
python checks/verify.py
python lean/scripts/sync_interfaces.py --check
python checks/package.py --check
```

The exact checker independently maps parents upwards from every child on
literal weighted trees. Recorded checks cover **364 inputs, 31,355 geometric
comparisons, 272 constructed witnesses and 1,207 scale-projection probes**,
including repeated labels, missing species, nonbinary vertices, fixed roots,
fixed scales, singleton inputs and an offset-only false positive.

## Prior work and remaining scope

The fixed-scale algorithm of
[Brejová–Královič (2020)](https://doi.org/10.3390/a13090225) is credited.
[Radoslav Chládek's 2019 thesis](https://www.dcs.fmph.uniba.sk/diplomovky/obhajene/Detail.php?id=454)
already used linear programming and root-edge enumeration for interval lengths,
and suggested incorporating scaling. The contribution here is the complete
unknown-scale solution, with all node variables eliminated to three scalar
variables and a cubic arithmetic bound.

Independently uncertain edge lengths, the stricter model prohibiting simultaneous
events, and minimum duplication/loss counts are outside this question. They are
not required to close its unknown-global-scale formulation.

The-Anh Vu-Le directed this work. OpenAI ChatGPT agents developed and cross-reviewed
the draft mathematics, Lean sources and implementation. No human line-by-line
review or original-author endorsement is claimed. Apache-2.0; see [LICENSE](LICENSE).
