# Quartet positivity and root-trapping two-blobs

This project addresses [`ane2024.1`](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions.tsv): Conjecture 6 of
[Ané, Fogg, Allman, Baños and Rhodes (2024)](https://doi.org/10.1007/s00285-024-02050-7).
A four-taxon network has a two-blob trapping its root; one pair of taxa descends
from each of the blob's two boundary populations. The conjecture says that its
matching quartet has probability at least **1/3**, even when the blob has arbitrarily
many reticulations.

The [paper](docs/paper.pdf), with [LaTeX source](docs/paper.tex), gives a general
argument through finite binary genealogies and sampling consistency. The submitted
Lean statements explicitly use concrete genealogy distributions, rather than
assuming the positivity inequality needed for the conclusion.

## Main result

Let `G m` be a probability distribution on actual binary genealogies of `m` labelled
lineages from each of two populations. Suppose that retaining any two distinct
lineages from each population gives the same matching-quartet probability `q`,
independently of `m`. Then **`q ≥ 1/3`**.

```lean
theorem two_population_matching_bound (G : GenealogyFamily) (q : ℝ)
    (hconsistent : PairConsistent (familyKernel G) q) : 1 / 3 ≤ q
```

The probability law is a finite mixture of concrete `BinaryTree` values, with
nonnegative weights summing to one and a bijective labelling of each tree. It has
no field assuming a positive quartet kernel or the target lower bound.

For the network multispecies coalescent, sampling consistency follows from
restriction of the within-population coalescent and of parental draws conditional
on their locus-specific inheritance probabilities. This includes independent,
common and Dirichlet-correlated inheritance. The paper documents that standard
model correspondence; a continuous-time coalescent simulator on a directed network
is not part of the Lean development.

If `s` is the probability that neither pair coalesces before entering the shared
ancestral structure, the stronger bound is

\[
P(a_1a_2\mid b_1b_2)\ge 1-\frac23s.
\]

For pair stems of lengths `t_u,t_v`, `s = exp(-t_u-t_v)`. A positive chance of
pre-boundary pair coalescence makes the one-third bound strict. Under exchangeability
within the pairs, the two other concordance factors are equal, so neither is larger
than the matching one. The nonnegative effective-edge consequence and the further
topological implication for the authors' Conjecture 7 use their published network
reductions; those graph-theoretic reductions are not newly formalized here.

## Proof

1. For a finite binary tree and two fixed leaves `a,b`, its quartet kernel
   `Q(a,b | c,d)` is positive semidefinite as a matrix in `c,d`. The proof is an
   induction on the two-child tree representation using a stronger residual-kernel
   inequality. Repeated samples use their natural clone convention: a repeated
   pair is a cherry; three or four identical samples get weight `1/3`.
2. For probability weights `μ,ν` on the leaves, put `σ = ν-μ`. Quartet symmetry gives
   the exact energy identity
   `F(μ,μ,ν,ν)-1/3 = F(μ,μ,σ,σ) ≥ 0`.
3. Sample with replacement from the `m` labelled leaves of each population. The
   chance of a repeat in at least one pair is `2/m-1/m²`; its matching score is one.
   Thus `1/3 ≤ (2/m-1/m²) + (1-1/m)² q`.
4. Arbitrarily large `m` force `q ≥ 1/3`. The Lean proof uses an explicit
   Archimedean contradiction, so no measure-theoretic limiting machinery is needed.

## Formal statements and layout

| Result | Lean module |
| --- | --- |
| Concrete tree, triple and quartet definitions | [`TreeDefs`](lean/RootBlob/TreeDefs.lean) |
| Quartet symmetries, resolution, bounds and clones | [`TreeLaws`](lean/RootBlob/TreeLaws.lean) |
| Positive quartet slices | [`TreePSD`](lean/RootBlob/TreePSD.lean) |
| Energy identity and paired sampling | [`QuartetAverage`](lean/RootBlob/QuartetAverage.lean) |
| Finite mixtures and relabelling | [`Mixture`](lean/RootBlob/Mixture.lean) |
| Exact collision correction and extension | [`Sampling`](lean/RootBlob/Sampling.lean) |
| Concrete finite genealogy distributions | [`GenealogyDefs`](lean/RootBlob/GenealogyDefs.lean) |
| Main population theorem and stem bound | [`GenealogyModel`](lean/RootBlob/GenealogyModel.lean) |
| Standalone statements and matching solutions | [`Palomar package`](lean/palomar/RootBlob/) |

The Challenge imports only Mathlib. Its definitions are copied exactly from the
three definition modules. The Solution imports the proof library and repeats each
Challenge statement unchanged. Only the Challenge's seven designated placeholders
contain `sorry`; the proof library and Solution contain none.

## Verification status

**All checks passed in [isolated CI](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46272484503/job/141376262728)**
on commit `0cad7d5f6141870a546cec8290e22d54a03277c7`:

- `lake build` compiled the complete proof library, Challenge and Solution.
- The all-declaration axiom audit permits only `propext`, `Classical.choice` and
  `Quot.sound`; the proof library and Solution contain no admissions.
- Sandboxed Comparator accepted all **seven** Challenge/Solution statements and
  their dependency definitions. Both Lean's kernel and the independent **NanoDa**
  checker accepted the exported proofs.
- The standalone-definition synchronization check passed. Supplementary rational
  computations in [`checks/verify.py`](checks/verify.py) checked 23 rooted tree
  shapes, 906 positive-semidefinite matrices and 47 exact collision identities.

The computations supplement the unrestricted Lean theorems. Independent agents
reviewed the mathematical argument and the model correspondence; no human
line-by-line review is claimed. The formalization boundary is stated above and
in the paper.

## Reproduce

Lean and Mathlib are pinned to `v4.37.0-rc1`. From this directory:

```sh
cd lean
lake exe cache get
lake build
python3 scripts/sync_challenge_defs.py --check
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/RootBlob/comparator.json
cd ..
python3 checks/verify.py
```

Comparator requires `bubblewrap` and `nanoda_bin` on `PATH`. The
[CI workflow](https://github.com/vltanh/phylogenetics-open-questions/blob/codex/blob-tree-certified-results/.github/workflows/blob-tree-proofs.yml)
installs NanoDa from pinned commit `90b9055e25a4e4a3fd0ad324649af8576dfa5754`.
Its configuration requests both Lean-kernel and NanoDa checks and permits only
`propext`, `Classical.choice` and `Quot.sound`. The axiom audit imports every library
module with proof bodies exposed and checks every declaration, including helpers.

For Palomar, the project path is `lean` in the standalone snapshot, or
`ane2024.1-root-blob-anomalies/lean` in the full repository. The registry metadata is
[`formalization.yaml`](lean/palomar/RootBlob/formalization.yaml). No submission to
Palomar or contact with the source authors has been made.

To rebuild the paper, run `latexmk -pdf paper.tex` in `docs/`.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI Codex agents developed the argument,
formalization and manuscript, with independent agent review of the mathematical
steps. No human line-by-line review is claimed. Apache-2.0, following the
[repository license](LICENSE).
