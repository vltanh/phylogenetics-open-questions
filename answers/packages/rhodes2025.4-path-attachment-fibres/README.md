# Exact average-distance fibres on a fixed path backbone

Partial result for [rhodes2025.4](../../../questions/rhodes2025.4.json).

Lean computes the finite route law of a ranked mixing graph. Raw feasibility uses a positive decoded stem and nonnegative masses with no isolated positive knot. The minimum and spectrum use an explicit run decomposition. The paper interprets the ordered metric knots as a specified caterpillar with corrected pendant lengths.

## Result

For a **known metric caterpillar backbone and known additional taxon**, consider
positive binary mixing DAGs whose sources attach strictly inside backbone
edges. The data are fixed-edge displayed-tree average distances. The model
allows reticulation stacks and does not impose a clock or tree-childness.

If `f_i` is the distance to anchor `i` after subtracting its known pendant
length, define `s_i = (f_(i+1)-f_i)/(t_(i+1)-t_i)`. The observable law has unique
canonical masses

```
p_0 = (1+s_0)/2
p_i = (s_i-s_(i-1))/2    (0<i<n)
p_n = (1-s_(n-1))/2
c   = (f_0+f_n-(t_n-t_0))/2.
```

- **Complete equivalence coordinates**. Two laws give the same average-distance
  profile exactly when their canonical masses and mean off-backbone length `c`
  agree.
- **Exact binary-positive feasibility**. `c>0`, all masses nonnegative, and no
  singleton positive-mass run. Strictly interior source positions avoid
  degree-four anchors and zero-length subdivisions.
- **Minimum attachment sites**. If positive run lengths are `r_1,...,r_b`, then
  `K = sum ceil(r_i/2)`. An explicit weighted path cover attains it. Alternating
  positive knots give a matching lower certificate.
- **Minimum reticulations and spectrum**. The least count is `K-1`, and every
  larger count has a positive binary realization with the same average
  distances. A literal ladder realizes the source law. Within-gap splitting
  preserves the profile while adding distinct sites.
- **Arbitrarily large required complexity**. Uniform positive masses on
  `2r+2` anchors require `r` reticulations within this class.

The general catalogue question remains open. This does not identify arbitrary
network topology, recover an unknown backbone, transfer the result to the
network coalescent or sequence data, or give a calibrated noisy-data estimator.

## Files

- [Manuscript source](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Formal coverage map](COVERAGE.md), with declaration-level model boundaries.
- [Source model](RESEARCH.md) and [proof outline](research/independent-source-review.md).
- `lean/PathAttachment/` covers finite laws, canonical inversion, path covers,
  exact feasibility and minima, graph counting, actual DAG routing, ladder
  construction, and same-profile refinements.
- `lean/palomar/PathAttachment/` contains independent Challenge/Solution, Comparator
  configuration, and official v0.4 metadata.
- [Exact decoder](checks/attachment.py) and [independent checks](checks/verify.py).

## Reproduce

```bash
python checks/verify.py
python checks/attachment.py checks/example.json
python lean/scripts/sync_palomar.py --check
python lean/scripts/audit_sources.py
```

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run the Lean checks from `lean/`.

```bash
lake build PathAttachment Palomar
lake env lean scripts/Audit.lean
lake comparator --config=palomar/PathAttachment/comparator.json
```

The exact checks compare the decoder against exhaustive edge covers and evaluate the displayed trees of positive ladders. They include the centered split construction, invalid profiles, repeated sources and endpoint exclusions.
