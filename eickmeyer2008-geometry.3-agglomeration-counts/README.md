# Counting neighbor-joining cones for a fixed topology

**Question:** `eickmeyer2008-geometry.3` — Distance-based inference, Eickmeyer–Yoshida (2008).

**Status: Partial.** The fixed-topology, full-dimensional agglomeration-cone count is answered by an explicit NJ/internal-tree correspondence and established shelling formulas. The broader face-structure question remains open. **Claimed** refers to this mathematical application and implementation; the Lean files are source-reviewed, uncompiled drafts.

## Result and attribution

Delete the leaves of a labelled unrooted binary tree with `n ≥ 4` taxa to obtain its internal skeleton `G`, with `m = n − 2` vertices. For a temporary root `r`, let `s_r(v)` be the descendant-subtree size at `v`. Then

\[
R(r)=\frac{m!}{\prod_v s_r(v)},\qquad C(T)=\frac12\sum_rR(r).
\]

For adjacent roots `u,v`, if the `v` component after deleting `uv` has `s` vertices,

\[
R(v)=R(u)\frac{s}{m-s},\qquad C_{uv}=R(u)\frac{s}{m-1}.
\]

`C_uv` counts cones whose final internal edge is `uv`. All counts use **O(n) integer arithmetic operations**, with exact divisions. This is not a linear bit-complexity claim. For `n = 3`, the answer is one cone and no terminal internal edge.

The rooted hook formula, root rerooting, half-sum shelling count, and degree-product lower bound are published combinatorics: [Gao–Peng (2021), Propositions 3.4/3.6, Corollary 3.5 and Theorem 3.8](https://doi.org/10.1007/s10801-020-00965-0), and [Shah–Zaman (2011), rumor centrality](https://doi.org/10.1109/TIT.2011.2158885). They are not claimed as new. [Davidson–Martín del Campo (2020), Definition 3.1 and Theorem 3.3](https://doi.org/10.3389/fgene.2020.584785) provide the NJ agglomeration/cone correspondence and ask the fixed-topology counting question in Problem 3.5.

The package supplies the explicit internal-skeleton/edge-shelling bridge, exact terminal-edge distribution, uniform combinatorial sampler, and a rational strict-metric witness construction. It also records the published consequence that caterpillar topologies uniquely minimize the count at `2^(n−4)`; more generally `C(T) ≥ 2^(n−4)(3/2)^b`, where `b` counts degree-three vertices of the internal skeleton. No new general hook-length, shelling-count, or extremal-tree theorem is claimed.

## What is counted

Each event removes a leaf of the current internal skeleton. The last two internal vertices can be exchanged without changing the NJ cone: at four active boughs the complementary pairs have identical `Q` scores. The sampler canonically sorts this terminal pair. Earlier choices have strict metric witnesses, so there is no additional generic-history identification.

These are full-dimensional agglomeration cones for one labelled topology. This does not count fan faces, quotient by tree automorphisms, sample cones by spherical volume, or compute distance to the boundary of a topology's union of cones.

## Files

- `docs/paper.tex`, `docs/paper.pdf`: manuscript with proofs, attribution, and formal-scope table.
- `src/count_cones.py`: exact counts, sampler, literal cherry-event translation, and strict-metric witnesses; Python standard library only.
- `checks/verify.py`, `checks/nj_independent.py`, `checks/nj_witness_independent.py`: independent finite checks.
- `lean/NJConeCounts/`: definitions and proof drafts, pinned to Lean/Mathlib `v4.37.0-rc1`.
- `lean/palomar/NJConeCounts/`: independent Challenge, matching Solution, Comparator configuration, and v0.4 metadata.
- `lean/scripts/Audit.lean`: library-wide standard-axiom audit prepared for a future Lean run.
- `docs/LITERATURE_AUDIT.md`, `docs/SELECTION.md`, `docs/VERIFICATION.md`: novelty screening and exact review scope.
- `palomar-submission.zip`: reproducible submission bundle; `SHA256SUMS` covers its inputs.

## Use the algorithm

From this directory:

```bash
python src/count_cones.py examples/six_taxon_balanced.json --sample 2026
```

The example has six taxa, twelve raw histories, and six cones. Each of its three internal edges is terminal in two cones. The JSON input has an `edges` list of pairs of string or integer node identifiers. Leaves must have degree one, internal vertices degree three, and the input must be a connected tree with at least three leaves. Branch lengths are not required. Integer counts in JSON are arbitrary-precision Python integers; consumers using floating-point JSON numbers must preserve large integers appropriately.

For Python use:

```python
import random
from count_cones import (
    adjacency, internal_skeleton, cone_counts,
    sample_history, sample_cone, cherry_history, realizing_metric,
)

graph = adjacency(edges)
core = internal_skeleton(graph)
counts = cone_counts(core)
cone = sample_cone(core, seed=2026)
history = sample_history(core, random.Random(2026))
events, final_boughs = cherry_history(graph, history)
metric = realizing_metric(graph, history)  # exact Fraction values, keyed by frozenset pairs
```

Add `src` to the Python import path when importing the module. The sampler chooses integer lotteries and is exactly uniform on combinatorial cones. Its simple list-building implementation takes **O(n²)** time in the worst case. It is not volume-weighted. Fixed seeds give reproducible samples for these supported identifiers. Witness construction certifies nonempty interiors; it is not a model of typical biological dissimilarities.

## Verification and submission scope

Run the delivered checks:

```bash
python checks/verify.py
python checks/nj_witness_independent.py
python checks/source_audit.py
```

Exact enumeration checks all **11,464** labelled binary trees through eight taxa. The independent literal-`Q` checker checks a sampled history for each of **1,069** trees through seven taxa. Further checks cover **483** final-pair fibres and **1,023** exact shuffle probabilities. These are finite checks, not arbitrary-size proofs.

The source/metadata audit uses PyYAML and jsonschema, listed in `checks/requirements.txt`; the algorithm and finite mathematical checks need only the Python standard library.

The Lean draft has **27** independent Challenge/Solution targets. Challenge definitions are a verbatim copy of `Defs.lean` and do not import the proof library. Library and Solution have no `sorry`, admitted proof, or custom axiom. The composed count theorem explicitly takes a root-decomposition equivalence; constructing that equivalence from an arbitrary external graph remains a paper representation argument. The general published geometric correspondence and Gao–Peng graph inequality are background, not disguised Lean axioms. The exact contract is in `docs/VERIFICATION.md`.

**Lean compilation, kernel verification, Comparator, NanoDa, and external Palomar submission have not been run.** The source has been reviewed and the package prepared for those steps. See `PALOMAR_SUBMISSION.md` for the exact commands and files. Do not describe this package as kernel-verified.
