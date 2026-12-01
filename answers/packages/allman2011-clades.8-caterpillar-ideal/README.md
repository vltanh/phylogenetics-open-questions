# The clade-invariant ideal of the five-taxon caterpillar

Question [`allman2011-clades.8`](https://doi.org/10.1016/j.jtbi.2011.08.006)
asks for the complete clade-probability ideals of two five-taxon species-tree
shapes under incomplete lineage sorting. This directory treats the caterpillar
`((((A,B),C),D),E)`. Its full ideal has an explicit generating set of degree at
most three, and **linear and quadratic invariants alone do not generate it**.
The pseudo-caterpillar part of the original question remains open here.

The [research draft](docs/paper.pdf) and [LaTeX source](docs/paper.tex) give the
argument, complete probability table, and its relationship to the question in
Allman, Degnan and Rhodes (2011), Appendix B. This is AI-assisted work without
independent human review.

## Result and proof

Write `x`, `y`, `z` for the survival parameters of the three internal branches.
An invertible affine change on the span of the 25 clade coordinates recovers

```
(z, y, yz, yz³, x, xy, xyz, xyz³, xy³, xy³z, xy³z³, xy³z⁶).
```

The image is a graph over the three coordinates `x`, `y`, `z`. Five quadratic
and four cubic graph equations generate its ideal. A section of the polynomial
substitution map proves completeness by induction on polynomials. Pulling back
the graph equations and adjoining the affine reconstruction relations gives
the full ideal in the original 25 clade coordinates.

The point `(0,1,0,0,1,1,0,0,0,0,0,0)` satisfies every invariant of degree at
most two, but evaluates `u₈ − u₅u₁²` to `−1`. A coefficient functional proves
this assertion for the entire space of quadrics, rather than a selected list.
Affine substitution transfers the obstruction to the original coordinates.

| Statement | Lean declaration | Source |
| --- | --- | --- |
| Exact affine coordinates and section | `cladeParam_factor`, `coordinate_section` | [Model.lean](lean/CladeIdeal/Model.lean) |
| General completeness argument | `kernel_eq_of_coordinate_relations` | [Kernel.lean](lean/CladeIdeal/Kernel.lean) |
| Complete nine-generator ideal | `normal_kernel` | [Normal.lean](lean/CladeIdeal/Normal.lean) |
| Full 25-coordinate ideal | `full_clade_ideal` | [Main.lean](lean/CladeIdeal/Main.lean) |
| Vanishing on the open parameter cube | `admissible_invariant_iff` | [Admissible.lean](lean/CladeIdeal/Admissible.lean) |
| Cubic necessity in both coordinate systems | `normal_kernel_not_generated_by_quadratics`, `clade_kernel_not_generated_by_quadratics` | [Obstruction.lean](lean/CladeIdeal/Obstruction.lean) |

## Formalization boundary

Lean defines the model by the explicit rational polynomial table printed in
the paper. It checks the algebraic kernel calculation against that table.
The continuous-time MSC construction is outside the formalization: two
independent exact calculations derive the table, one by rooted merger histories
and the other by set partitions with a clade-event flag. The second computes
branch weights from the pure-death ODE; the first uses partial fractions.
Both use rational arithmetic throughout.

The quadratic space is the linear span of `1`, variables, and products of two
variables. The admissibility theorem uses the rational open unit cube to
certify polynomial identity. No claim is made of a minimum-cardinality
generating set, numerical robustness, or a finite-sample accuracy improvement.

## Reproduction

Lean and Mathlib are pinned by `lean-toolchain` and `lake-manifest.json`.
From `lean/`:

```sh
lake exe cache get
lake build
lake env lean scripts/FullAudit.lean
python3 scripts/sync_challenge_defs.py --check
```

From this directory, using Python 3 with SymPy 1.14:

```sh
python3 checks/verify.py
python3 checks/coalescent_map.py
```

The independent check verifies all 25 probabilities, normalization, the exact
affine inverse, and the obstruction on all 91 monomials of degree at most two.
It passes. The [ILS proofs workflow](https://github.com/vltanh/phylogenetics-open-questions/blob/2b251263fd852bebe337fac1150d232635b4c5f3/.github/workflows/ils-proofs.yml) requires
the full Lean build, a standard-axiom audit, definition fidelity, and these exact
checks. It also compares all five Palomar statements and checks their proofs
with Lean and NanoDa in a sandbox. Project modules are rebuilt from source;
pinned dependency build caches are trusted and reused. Comparator JSON reports
are retained as CI artifacts. The pinned build, all five target axiom checks, NanoDa and Lean pass. The enforcing whole-library audit checks 89 declarations with standard axioms only. All existing mathematical sources and submission interfaces are unchanged. See [the executed verification record](docs/VERIFICATION.md).

To build the paper, run `pdflatex paper.tex` twice from `docs/`.

## Palomar package

[`lean/palomar/CladeIdeal/`](lean/palomar/CladeIdeal/) contains standalone
challenge statements, the supplied solution, comparator configuration, and
`formalization.yaml`. The challenge imports the shared, theorem-free
[`CladeIdeal.Defs`](lean/CladeIdeal/Defs.lean) module and contains intentional
`sorry` placeholders. The library and solution must compile without `sorry`;
their permitted axioms are only `propext`, `Classical.choice`, and `Quot.sound`.
`scripts/sync_challenge_defs.py` checks that the shared module imports only
Mathlib, contains no theorem, axiom, or proof hole, and that the challenge and
solution have identical theorem statements. Submission and acceptance are not claimed.

The [pseudocaterpillar checkpoint](docs/pseudocaterpillar-notes.md) records a
rank calculation and generic reconstruction for the other shape, together with
the missing ideal-completeness argument. It is outside the verified paper and
submission claims.
