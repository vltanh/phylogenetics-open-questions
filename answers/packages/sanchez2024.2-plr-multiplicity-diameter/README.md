# Sharp PLR diameters for α ≥ 1/2

**Question:** `sanchez2024.2`. This package proves exact formulas for all three
diameter settings requested by the original authors, for independent path and
label coefficients **a ≥ b ≥ 0**, hence for the original PLR parameter
**1/2 ≤ α ≤ 1**. The remaining parameter range is open here.

## Results

Let `m(v)` be the number of gene leaves assigned below species vertex `v`,
let `k` be the number of represented species, and define

\[
J=\sum_{v\ne r(S)}\max\{m(v)-1,0\}.
\]

Write `m` for the total number of genes, `n` for the number of species leaves,
and `h(S)` for the species-tree height in unit edges. For `a ≥ b ≥ 0`:

| Fixed information | Exact maximum |
| --- | --- |
| Species tree and every gene multiplicity | `2aJ + 2b(k−1)` |
| Species tree and total gene count `m` | `2a(m−1)h(S)` |
| Species count `n` and gene count `m` | `2a(m−1)(n−1)` |

For original PLR, substitute `a = α`, `b = 1−α`. All formulas include the
one-species and one-gene cases. Populations are nonempty; species may have
zero genes.

The fixed-population result is stronger than a numerical upper bound. Both
`P ≤ 2J` and `P+L ≤ 2(J+k−1)` are proved, and one pair simultaneously attains
`P=2J`, `L=2(k−1)`. Both gene trees are binary and have the same leaf-labelled
topology. One is the species-congruent graft construction; the other maps
every internal vertex to the species root and labels it duplication.
The size maxima are attained by concentrating the genes at a deepest
species leaf, and then by choosing a species caterpillar.

The coefficient restriction is sharp for the fixed-population formula.
A verified binary pair on three genes in two species has `P=1`, `L=3`,
`J=1`, and `k=2`. Its cost exceeds the formula whenever `a<b`. For PLR this
is `3−2α > 2` for every `α<1/2`. This disproves extension of the formula;
it does not determine the actual diameters in that interval.

## Model and scope

The proofs use the original general reconciliation model. Ancestral species
maps need not be LCA maps. Duplication vertices may have any arity at least
two. Speciations have exactly two children in opposite species branches.
Gene identities are unique, and every compared pair has the same population
and assignment. Trees may order their children differently. Actual gene-tree
LCA correspondences are proved to exist and are required in every distance
statement; they are not freely chosen cost-minimizing correspondences.

The formal species representation is an arbitrary finite rooted binary
shape with Boolean root paths. Canonical identities `(species, index)`
enumerate the prescribed multiplicities. The fixed-population space contains
all admissible gene topologies, event labels, ancestral maps, and leaf orders
on that population. The formalization proves that the omitted leaf terms in
the internal-vertex sums are zero.

This is a scoped partial answer to the catalogue row, not a claim to have
solved its `α<1/2` cases. No ELRF algorithm or sharp ELRF diameter is claimed.

## Contents and verification

- `docs/paper.tex`, `docs/paper.pdf`: draft paper; every numbered claim maps
  to a checked Palomar solution target.
- `lean/PLRDiameter/`: the full model, capacity bounds, attaining construction,
  exact diameter theorems, threshold example, and size maxima.
- `lean/palomar/PLRDiameter/`: separate Challenge and Solution,
  `formalization.yaml`, and Comparator configuration with NanoDa enabled.
- `lean/scripts/Audit.lean`: axiom audit for all 15 targets and key model
  and construction lemmas.
- `checks/diameter.py`: exact rational evaluator on integer multiplicities.
- `checks/verify.py`: independent finite reconstruction, reconciliation,
  LCA, and component-cost checks for 196 populations and the cutoff example.

The pinned native Lean compiler verified the mathematical modules and all
15 solution statements with `autoImplicit=false`. Their axiom dependencies
are only `propext`, `Classical.choice`, and `Quot.sound`. The solution contains
no admitted lemmas or custom axioms. Fifteen intentional theorem holes occur
only in the Challenge.

The complete clean sandboxed Comparator check **passed** for all fifteen
targets, including exact statement comparison, permitted axioms, Lean and
NanoDa kernels. The [accepted report](docs/comparator-ci-report.json) comes from
[GitHub Actions run 46284544945](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46284544945/job/141414072609),
commit `00b0775ec72450ca40ce7c0fa9b7155abdf893e0`.
See [VERIFICATION.md](VERIFICATION.md) for provenance and the earlier local
sandbox limitation. The package is ready for submission; it has not been
submitted to Palomar.

## Reproduce

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/verify_statements.py
lake comparator --config=palomar/PLRDiameter/comparator.json --json
```

The project pins Lean `v4.37.0-rc1` and Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8` in `lake-manifest.json`.
Challenge and Solution share only pure model-definition modules. The
Challenge imports no mathematical proof module, and Solution does not import
Challenge. This preserves identical definitions without relying on copied
declarations whose generated auxiliary names can differ.

From the question directory:

```sh
python checks/diameter.py '[[2,0],[1,3]]' --alpha 3/4
python checks/diameter.py '[2,1]' --path-weight 2 --label-weight 1
python checks/verify.py
pdflatex -output-directory=docs docs/paper.tex
pdflatex -output-directory=docs docs/paper.tex
```

The evaluator takes a binary species tree as nested two-element JSON arrays;
an integer leaf gives its gene multiplicity. Zero-count leaves retain their
original species-tree positions. It uses a postorder traversal and exact
integer/rational arithmetic, without enumerating genes. It rejects weights
outside the proved range. The Python implementation and its runtime analysis
are outside Lean's kernel.

## Sources and review status

- [PLR journal article (2025)](https://doi.org/10.1186/s13015-025-00284-8),
  especially Theorem 3 and the following diameter questions.
- [WABI conference article (2024)](https://doi.org/10.4230/LIPIcs.WABI.2024.20),
  the source underlying the catalogue identifier.
- `RESEARCH.md` records the bounded selection and literature audit.

The draft and formalization were prepared with OpenAI Codex and parallel
AI agents. Their mathematical and model reviews are AI reviews. The source
authors were not contacted; no human review, endorsement, publication, or
Palomar submission/acceptance is claimed.
