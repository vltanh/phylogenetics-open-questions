## Result — Claimed

Addresses **fischer2020-treebased.5**, Fischer–Francis Conjecture 6.6 (2020).

The conjectured upper bound `e(N) ≤ 2ℓ(N)` fails. The paper gives an eleven-vertex
binary rooted network with one labelled leaf, `ℓ(N)=1` and `e(N)=3`, together with an
explicit optimal augmentation. One-leaf binary networks are explicitly included in
the original paper's Figure 14.

The lower bound comes from a general ordered-antichain obstruction: `q` temporally
ordered antichains, each larger than the leaf set, require at least `q` additions.
It permits arbitrary legal sequences, including subdivision of previously inserted
linking arcs.

## Prior work audit

Searched the main checkout, all 308 fetched remote references, GitHub issue/PR text,
the source paper and later literature. No earlier treatment of this question in the
repository or literature resolution of its upper inequality was found. The audit and
access limitations are recorded in `docs/novelty-audit.md` and
`checks/repository_audit.json`. Existing path-cover, leaf-addition and support-network
results are credited; none is presented as new.

## Deliverables

- A self-contained paper in `docs/paper.tex` and `docs/paper.pdf`.
- A matching Lean source draft proving the graph-level obstruction and concrete
  counterexample, with genuine arborescence and raw-operation definitions.
- The reference Palomar layout: shared definitions, standalone Challenge, Solution,
  metadata, comparator configuration, pinned toolchain and audit commands.
- Independent exhaustive verification of all 144 legal single additions and all
  30,116 legal two-addition sequences from the counterexample.
- Stronger extension notes: a uniform family with `ℓ=1`, `e=m+1`; a polynomial-time
  construction using at most `|V|−2` additions; and the lower inequality `ℓ≤e`.

## Verification and scope

**Claimed; source-reviewed, uncompiled.** No Lean compilation, kernel axiom audit,
Comparator or Nanoda run is claimed. Library and Solution source contain no proof
holes or added axioms. The Challenge has the three intentional theorem placeholders
used by the reference layout.

The **primary paper and Palomar scope match**: general obstruction and exact concrete
counterexample. The stronger extension results have complete handwritten arguments
and independent computational checks, but **partial Lean formalization**, explicitly
listed in their notes. General optimal-distance complexity remains unclaimed.

This PR adds exactly one question directory. The catalogue and other question
directories are unchanged.
