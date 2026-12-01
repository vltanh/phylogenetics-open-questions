# An exact blind spot of quartet singular spectra

**Question:** `long2019.3` (Long and Kubatko, 2019). **Research status: Partial.**
**Build status: verified.** The Lean build, 17-declaration axiom audit, exact independent
checks, and all 17 Palomar Comparator obligations pass. Both Lean's kernel and NanoDa
accept the solution. See the [verification record](docs/verification.md).

The [paper](docs/paper.pdf) addresses why small SVDQuartets rank residuals do not by
themselves certify coalescent-model fit. The [LaTeX source](docs/paper.tex) gives the
statements, proofs, literature context, and the exact formalization boundary.

## Results

Recoding the nucleotide alphabet at a single taxon merely permutes the rows of each
quartet flattening. The complete sets of distances to every rank class, and hence all
singular spectra, remain unchanged. This identity also holds for every finite empirical
alignment. Yet a recoding can turn a positive pair contrast into a negative one and put
the distribution a positive total-variation distance from every distribution with a
Gram pair matrix. Common stationary clock models have such pair matrices, including
nonreversible kernels when the two leaves share the same conditional transition.

The explicit finite Jukes--Cantor clock-star witness has retention parameter `0 < b < 1`:
its recoded distribution remains strictly positive, has identical spectral summaries,
and lies at least `b²/2` in total variation from the Gram-pair class. This witness is a
substitution-tree model; it is not asserted to be a positive-population-size MSC model.

A second family is

`p_a(i,j,k,l) = (1 - a s_i s_j) / 256`, with `s = (1,1,-1,-1)`.

For `0 ≤ a < 1`, it is strictly positive, has uniform one-taxon marginals, and all three
flattening ranks are at most two. Its exact total-variation distance from probability
tensors with a Gram pair is `a/2`, attained by the uniform independent tensor.

## What remains open

This does not prove a finite-data error rate for SVDQuartets or a uniform spectral margin
for wrong splits inside a nondegenerate MSC parameter region. The 2021 Long--Kubatko
follow-up already distinguishes rank varieties from phylogenetic model sets and gives
rank-score hypothesis tests. This draft credits those facts and supplies the explicit
samplewise and quantitative obstruction; it does not claim that the general observation
“rank is not model membership” is new.

The formal statements concern actual finite tensors, Mathlib matrix rank, rank-constrained
Frobenius-distance sets, finite empirical counts, a finite Gram factorization, and the
explicit JC star. Continuous coalescent processes and their translation to Gram pairs are
background mathematics outside the Lean development. Eckart--Young's equivalence between
rank residuals and singular values is also external; the stronger rank-distance set equality
itself is formalized.

An unimplemented resolved-quartet witness and a suggested proof decomposition are
recorded in [research notes](docs/research-notes.md).

## Reproduce

Lean and Mathlib are pinned at `v4.37.0-rc1`.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge.py --check
lake env lake comparator --config=palomar/SVDSeparation/comparator.json
cd ..
python3 checks/verify.py
```

`checks/verify.py` uses exact rational arithmetic and independent Gaussian elimination.
It checks normalization, strict positivity, all four marginals, ranks `[1,2,2]`, the sharp
distance witness, the JC collision, and the finite empirical recoding identity. It is
computational evidence, not a substitute for the proofs.

`python3 checks/contrast_certificate.py quartet.fasta` computes the fixed contrast and
an exact lower bound on the **empirical tensor's** distance to the Gram-pair class.
It accepts exactly four equally long unambiguous DNA sequences. The output is not a
population confidence bound or a statistical significance test.

Rebuild the manuscript with `pdflatex paper.tex` twice in `docs/` (or `tectonic paper.tex`).

## Layout and Palomar

| Path | Purpose |
| --- | --- |
| `lean/SVDSeparation/Defs.lean` | Definitions used in the statements |
| `lean/SVDSeparation/Main.lean` | Sharp rank-two construction and total-variation inequalities |
| `lean/SVDSeparation/Recoding.lean` | Rank-distance invariance and empirical recoding |
| `lean/SVDSeparation/Models.lean` | Gram positivity and positive JC witness |
| `lean/palomar/SVDSeparation/` | Challenge, Solution, Comparator configuration, metadata |
| `lean/scripts/sync_challenge.py` | Reproduce and compare exact definition/theorem text |
| `lean/scripts/Audit.lean` | Print axioms of each submission theorem |
| `docs/paper.tex`, `docs/paper.pdf` | Coherent research manuscript |
| `checks/` | Exact independent checks and contrast diagnostic |

The Palomar project path is `long2019.3-svd-separation/lean`. Challenge obligations contain
intentional `sorry` placeholders. The implementation and Solution contain no placeholders.
The Comparator configuration allows only `propext`, `Quot.sound`, and `Classical.choice`.
No submission to an external registry has been made.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI Codex wrote the mathematical draft,
formalization, checks, and package. No human line-by-line review is claimed.
Apache-2.0, following the repository license.
