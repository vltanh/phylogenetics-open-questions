# Consistent Kimura two-parameter labelings

Answer to catalogue question `sturmfels2005.4`, posed in Section 6.5 of
[Sturmfels and Sullivant (2005)](https://arxiv.org/abs/q-bio/0402015).

For **every binary tree with `n ≥ 2` unrooted leaves**, the number of distinct
consistent K2P edge labelings is

\[
N_n=\frac{(2+\sqrt2)^n+(2-\sqrt2)^n}{4}.
\]

It is independent of tree shape. The integer recurrence is `N₁ = 1`, `N₂ = 3`,
`Nₙ₊₂ + 2Nₙ = 4Nₙ₊₁`. Counts for `n = 2,…,8` are
**3, 10, 34, 116, 396, 1,352, 4,616**. The count is OEIS A007052, which
Clark and Richmond derived for nested convex topologies. [Clark and Richmond (2015)](https://doi.org/10.2140/involve.2015.8.25)

The statement uses the source's augmented-tree convention: a rooted tree with
`m` ordinary leaves has an added root edge and `n = m + 1` unrooted leaves.
That root edge retains its K2P label. The original leaf-input map has `4^m`
inputs; it is present explicitly in both the paper and Lean definitions.

## Characterization and strengthening

Write the labels as `0`, `1`, and `s`, where `s` identifies the two group states
`(1,0)` and `(1,1)`. A labeling is consistent exactly when every interior vertex
has incident labels of one of the forms `000`, `011`, `0ss`, or `1ss`, in any
order. This local criterion specializes the source's existing friendly-labeling
gluing theorem; that general principle is credited as prior work.

The complete fibre is also described. Let `J` count forks whose two child edges
both have label `s`, and let `ε` indicate that label on the stem. Then the
labeling has exactly **`2^(J+ε)` actual leaf-group lifts**, or **`2^J`** if a
particular permitted stem group element is prescribed. If `E` counts the ordinary
leaf edges labeled `s`, then `E = 2J + ε`. Choosing the stem representative and
one bit at each joining fork parametrizes the whole fibre.

The reference implementation supports consistency testing, exact counting,
construction of lifts, complete fibre parametrization, and ranking/unranking of
consistent labelings. It uses exact integers. The proof covers arbitrary binary
tree size; the numerical checks are corroboration.

## Deliverables

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean definitions](lean/K2PLabelings/Defs.lean), with the actual leaf-input map.
- [Local realizations](lean/K2PLabelings/Realization.lean),
  [cardinality proof](lean/K2PLabelings/Counting.lean), and
  [actual fibre proof](lean/K2PLabelings/Fibres.lean).
- [Palomar package](lean/palomar/K2PLabelings/): standalone Challenge,
  matching Solution, Comparator configuration, and v0.4 metadata.
- [Exact reference algorithms](checks/k2p.py),
  [independent checks](checks/verify.py), and [recorded output](checks/RESULTS.txt).
- [Scope, prior work, and next strengthening](SCOPE.md).
- [Complete submission archive](submission/palomar-submission.zip), with a
  [file manifest](submission/manifest.json) and [SHA-256 checksum](submission/SHA256SUMS).

The cardinality proof constructs a bijection between raw legal edge labelings
and explicit finite records, identifies those with the image of the actual
leaf-group map, and only then proves the transfer recurrence. The fibre proof
partitions actual input assignments by their subtree sums. Neither result
assumes its desired count as a hypothesis or defines the count by recurrence.

## Verification status

**Verified in Lean.** The pinned build, enforcing axiom audit, and sandboxed
Comparator accepted all 13 theorem targets using Lean's default kernel. The
library and Solution use only `propext`, `Quot.sound`, and `Classical.choice`.
The standalone Challenge uses the same canonical definitions and has 13
intentional theorem placeholders.

Completed exact checks:

| Check | Cases |
| --- | ---: |
| Ordinary-leaf group assignments, all 25 unordered rooted shapes through seven ordinary leaves | 208,468 |
| Independently enumerated raw edge assignments, through five ordinary leaves | 63,696 |
| Actual fibres and ranking inverses | 60,355 |
| Constructions with prescribed stem representatives | 85,354 |
| Complete fibre parametrizations | 1,467 |
| Integer evaluations of the radical formula | 200 |
| Larger-tree exact round trips, up to 100 ordinary leaves | 1,000 |

All 13 Challenge/Solution/library statement headers and shared definitions were
compared. Metadata validates against the official v0.4 schema. The PDF was
rendered and visually inspected. Root and research-agent reviews checked the
mathematics and source; no human peer review or exhaustive novelty certification
is claimed.

## Reproduce

From this directory:

```sh
python3 checks/verify.py
python3 checks/verify_package.py
python3 checks/make_submission.py
sha256sum -c submission/SHA256SUMS
```

The pinned build and axiom audit can be reproduced from the Lean project:

```sh
cd lean
lake exe cache get
lake build
python3 scripts/sync_challenge_defs.py --check
lake env lean scripts/Audit.lean
```

Lean is pinned to `v4.37.0-rc1`; the manifest pins Mathlib to
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The local Comparator run used
separate Challenge and Solution exports with NanoDa disabled. The submission
configuration enables NanoDa. The prepared submission project path is
`sturmfels2005.4-k2p-consistent-labelings/lean`.

Rebuild the paper using a configured LaTeX installation:

```sh
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex produced the research draft,
proof source, algorithms, and packaging; the parent agent independently reviewed
the mathematical argument and proof source. The source authors have not been
contacted. Apache-2.0, as in the repository.
