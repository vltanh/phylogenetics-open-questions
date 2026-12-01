# An independent standard-library proof of the common spectrum

This directory gives an independent proof of the complete-spectrum theorem in the [parent question package](../README.md), using only Lean's standard library. Both proofs address **fischer2023-balance.11** for every finite rooted binary tree size. The parent proof refines multisets of powers of two and assembles a spine; this proof uses a direct induction with leaf attachment and uniform cherry expansion. It verifies the same result, rather than recording another newly settled question.

Let `w(n)` count the ones in the binary expansion of `n`. For `n ≥ 2`, both spectra are

\[
\{k\in\mathbb N : w(n)\le k+1,\quad k+2\le n,\quad k=1\Longrightarrow w(n)\ne1\}.
\]

Equivalently, every value from `w(n) − 1` through `n − 2` occurs, with value `1` omitted when `n` is a power of two. At one leaf, both indices are zero. **Every permitted value has a simultaneous witness:** a single tree on which both indices equal that value. Consequently, every integer-valued tree statistic lying pointwise between these two indices has the same complete spectrum.

[Paper](docs/paper.pdf) · [LaTeX source](docs/paper.tex) · [Main Lean theorems](lean/IndexSpectra/Main.lean) · [Independent checker and witness constructor](checks/verify.py)

## Relationship to the source problem

Rogers introduced `J` in [1996](https://doi.org/10.1093/sysbio/45.1.99). [Kersting and Fischer (2021)](https://doi.org/10.1016/j.mbs.2021.108690) established the common extremal values and extremal trees of the two indices. The [2023 survey](https://doi.org/10.1007/978-3-031-39800-1), §26.3.3 p. 359, asks about the observed agreement in their numbers of distinct values.

The shared result determines the complete spectrum, its only missing internal value, and simultaneous constructive attainment at every leaf count. This package supplies an independent proof and a dependency-free formalization. The question is from 2023; it is not presented as a decades-old conjecture. The indices can still differ on an individual tree, and their distributions are not identified by this result.

## Proof

Both indices lie between `w(n) − 1` and `n − 2`. Either index can equal one only when `w(n) = 2`. To realize every remaining value, the proof uses two operations:

- Replace each leaf by a cherry: the leaf count doubles and both indices stay unchanged.
- Attach a new leaf above a tree of at least two leaves: the leaf count and both indices increase by one.

A single exceptional odd-size step joins a zero-index tree of `m` leaves to its leaf extension of `m + 1` leaves. A strong induction proves simultaneous attainment for every admissible pair `(n,k)`.

The formal objects are actual inductive binary trees. `ShapeEq` is rooted isomorphism allowing daughter swaps at every vertex; the symmetry index does not confuse unordered shape equality with equality of plane representatives. No unproved bridge, finite-size assumption, or optimization oracle occurs.

## Paper and Lean correspondence

| Result | Main declarations |
|---|---|
| Binary-weight identities and inequalities | `weight_even`, `weight_odd`, `weight_add_le`, `weight_lt`, `weight_two_powers` |
| Bounds and zero-index structure | `weight_rogers`, `rogers_le_symmetry`, `symmetry_upper`, `zero_power`, `zeros_same_shape`, `zero_symmetry` |
| Exact exclusion at value one | `one_weight_two`, `one_symmetry_weight_two` |
| Tree operations | `shape_inflate`, `rogers_inflate`, `symmetry_inflate`, `realizes_double`, `realizes_extend`, `realizes_join` |
| Simultaneous attainment | `admissible_realized` |
| Complete spectra | `rogers_spectrum`, `symmetry_spectrum` |
| All intermediate integer-valued tree statistics | `intermediate_spectrum` |
| Original distinct-values question | `spectra_equal`, `spectrum_card_equal` |

All declarations are in namespace `IndexSpectra`. `spectrumCount` counts distinct attainable entries in the finite range `0, ..., n − 1`; `rogers_lt_leaves` and `symmetry_lt_leaves` prove that this range includes every value.

## Reproduction

Lean is pinned at `v4.37.0-rc1`. The proof uses only Lean's standard library and has no external package dependencies.

```sh
cd lean
lake build
lake env lean -j1 scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/IndexSpectra/comparator.json
cd ..
python3 checks/verify.py
cd docs
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The normal `lake build` passed (19 jobs). The fail-on-error axiom audit checked all **289** library and Solution declarations and accepted only Lean's standard axioms. The independent Challenge definition-copy audit also passed.

The checker enumerates all 19,767 unordered rooted binary shapes through 16 leaves, checks all 7,802 simultaneous witnesses for admissible pairs through 128 leaves, and checks additional dyadic-boundary witnesses through 1,025 leaves. These are independent checks, not assumptions of the arbitrary-size Lean proof.

The witness constructor rejects infeasible values:

```python
from checks.verify import witness, statistics

assert statistics(witness(257, 2))[:3] == (257, 2, 2)
# witness(256, 1) raises ValueError
```

## Palomar

The project path is `fischer2023-balance.11-rogers-symmetry-spectrum/standard-library-proof/lean`. The submission files are in [`lean/palomar/IndexSpectra`](lean/palomar/IndexSpectra): `Challenge.lean`, `Solution.lean`, `comparator.json`, and `formalization.yaml`.

The Challenge copies the semantic definitions independently; the synchronization script verifies exact agreement with the library. Its six theorem placeholders are intentional. The library and Solution have no placeholders. **The sandboxed Comparator and NanoDa checks passed:** the Comparator reported `judgement: accepted`, and NanoDa reported success in [CI run 46271194919, job 141372267105](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46271194919/job/141372267105), at commit `08c1c2284580c013ee44fc52f9f5ebd2002dde6f`. The earlier local attempt was blocked by the container's `bwrap` network-namespace restriction; verification succeeded on the CI runner using the sandbox. The package is prepared for submission. These checker results do not constitute Palomar submission, acceptance, or publication.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex developed the proof, Lean sources, checker, and manuscript. Lean checks the formal proof; the source interpretation and novelty comparison remain subject to scholarly review. Apache-2.0, as in the repository's [license](../../../docs/LICENSE).
