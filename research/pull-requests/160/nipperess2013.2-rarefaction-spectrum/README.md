# What a PD rarefaction curve identifies

Question **`nipperess2013.2`** asks how the phylogenetic-diversity (PD) rarefaction curve depends on tree shape and the distribution of individuals. This package characterizes exactly the information retained by its **conditional mean**, for arbitrary finite marked trees. It includes interior marks and repeated observations at a single location.

## Results

| Result | Scope |
| --- | --- |
| Complete rooted characterization | For a known population size `N`, two complete rooted mean curves agree exactly when their total active snip lengths at every distal mark count agree. A triangular decoder recovers all coefficients. |
| Complete unrooted characterization | The complete curve determines exactly the total length at every smaller split count. If those counts are at most `h ≤ floor(N/2)`, only the highest `h` depths, `N-h+1,…,N`, are needed. |
| Sharp measurement budget | Any fixed choice of fewer than `h` depths misses some two distinct strictly positive spectra. The obstruction already occurs on one fixed marked path. |
| Uniform topology ambiguity | For every `N ≥ 9`, two nonisomorphic **rooted** binary unit-edge shapes, with one mark per leaf, have identical rooted and unrooted mean curves. |

Inactive snips are excluded: zero distal marks are invisible to rooted PD, and zero/full splits are invisible to unrooted PD. The recovered total is the observed span, not the length of unused reference branches. The characterization concerns means; it does not assert equality of variances or entire sampling distributions.

The [paper](docs/paper.pdf) supplies all proofs. Its seven numbered results map to **20 independent Palomar targets**, including the actual finite-subset model and the recursive descendant-cut construction for the tree examples. The [selection record](docs/SELECTION.md) gives priorities and excluded earlier work.

## Practical decoder

Let `u[a-1]` be total snip length with smaller split side `a`, and `F[m]` the exact unrooted mean. Recover `L = F[N]`; for `a = 1,…,h-1`, set

```text
u[a-1] = choose(N,N-a) * (L-F[N-a])
         - sum(u[b-1] * choose(N-b,N-a), b=1,…,a-1)
u[h-1] = L - sum(u[0:h-1])
```

This costs `O(h²)` arithmetic operations after its means and binomial coefficients are available. Integer bit costs and input preparation are separate. The rooted decoder uses `O(N²)` operations. Exact rational implementations are in [checks/spectrum.py](checks/spectrum.py).

For `N=8`, spectrum `(2,3,5,7)` is recovered from only

| Depth | Mean unrooted PD |
| ---: | ---: |
| 5 | `887/56` |
| 6 | `459/28` |
| 7 | `67/4` |
| 8 | `17` |

These are exact inverse formulas. Conditioning and stability with noisy or rounded mean values remain open here.

## Validation status

**Source-reviewed, uncompiled draft.** The proof library and Solution contain no admissions or custom axioms. This is a source statement, not a claim that Lean has accepted the files. Lean elaboration, kernel checking, executing the axiom audit, Comparator, NanoDa, and Palomar acceptance have **not** been run. Nothing has been submitted to Palomar.

Completed checks:

- **2,117 exact comparisons**: actual-subset means, both decoders, all support bounds through `N=60`, positive collision witnesses, marked paths, all 512 subsets of each nine-leaf gadget, and a growing family of tree shapes.
- Literal equality of copied Challenge definitions and all 20 Challenge/Solution/library target signatures; distinct target names and admission scan.
- Schema validation of `formalization.yaml` against the v0.4 schema.
- Mathematical and proof-source cross-review, and rendered inspection of the six-page PDF.

Small-tree enumeration finds no size-spectrum collision through eight leaves and one pair at nine. This is recorded as computational evidence; the theorem claims existence for all `N ≥ 9`, not formally proved minimality.

## Reproduce and later validate

The first three commands require only Python's standard library and do not run Lean:

```sh
python3 checks/verify.py
python3 checks/spectrum.py
python3 lean/scripts/sync_challenge_defs.py --check
```

For later kernel and Palomar validation:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/RarefactionSpectrum/comparator.json
```

Lean and Mathlib are pinned to `v4.37.0-rc1`; the manifest is copied from the requested Fischer reference layout. The axiom audit traverses all proof-library declarations and exported targets, allowing only `propext`, `Classical.choice`, and `Quot.sound`. Its execution is a required later validation step.

Rebuild the PDF with two runs of `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` in `docs/`. Rebuild the standalone source archive with `python3 checks/package.py`. The Palomar project path inside the archive is `nipperess2013.2-rarefaction-spectrum/lean`.

## Prior work and remaining work

The source is Nipperess–Matsen, [*The mean and variance of phylogenetic diversity under rarefaction* (2013)](https://doi.org/10.1111/2041-210X.12042), especially its discussion on p. 571. The forward formulas and branch-abundance length coefficients are credited, including [Chao et al. (2015)](https://doi.org/10.1111/2041-210X.12247) and [Nipperess (2016)](https://doi.org/10.1007/978-3-319-22461-9_10). Related invertible PD transforms appear in [Bryant–Klaere (2012)](https://doi.org/10.1007/s00285-011-0409-5). Binomial inversion and the linear dimension argument are not claimed as new.

The contribution developed here is the inverse characterization, sharp high-depth observation budget, and uniform topology ambiguity for this mean rarefaction problem. A bounded literature search did not establish priority. See [docs/AUDIT.md](docs/AUDIT.md) for source fidelity and statement alignment.

The broader sensitivity question remains open beyond this precise mean characterization: variance and joint moments can retain information that means discard; low-depth measurement design, stable estimation from noisy curves, and biological or reference-tree uncertainty need further work.

## Layout and credits

- `docs/`: six-page manuscript, TeX, selection and audit records.
- `lean/RarefactionSpectrum/`: definitions, actual subset counting, inversion, sharp lower bound, and explicit tree witnesses.
- `lean/palomar/RarefactionSpectrum/`: standalone Challenge/Solution, Comparator settings, and registry metadata.
- `lean/scripts/`: literal source-alignment check and enforcing axiom audit.
- `checks/`: exact evaluator, independent tests, and deterministic archive builder.

The-Anh Vu-Le directed the work. OpenAI Codex developed the draft with parallel research and cross-review. No human line-by-line review is claimed. Apache-2.0; see [LICENSE](LICENSE).
