# The common spectrum of Rogers' J and the symmetry nodes index

Fischer et al. asked why these two indices take equally many distinct values on unlabelled rooted binary trees. They have the same set of values for every positive leaf count $n$. Write $w(n)$ for the number of ones in the binary expansion of $n$. The common spectrum is the integer interval from $w(n)-1$ to $\max(0,n-2)$, with 1 deleted at powers of two $n\ge4$. Every value has a single tree attaining it for both indices. Such a witness can always be assembled by attaching perfect binary blocks along one spine. [Survey, Section 26.3.3](https://doi.org/10.1007/978-3-031-39800-1_26) · [Draft paper](docs/paper.pdf)

The same spectrum holds for every integer statistic $F$ with $J(T)\le F(T)\le\mathrm{SNI}(T)$ on each tree. For $n\ge 2$ the number of values is $n-w(n)-\mathbf1_{\{n\ge4,\ n\text{ a power of two}\}}$. Kersting and Fischer previously proved the common extrema and characterized the trees attaining them. [Prior work](https://doi.org/10.1016/j.mbs.2021.108690)

## Proof and verification

| Paper claim | Lean declaration in namespace `SymmetrySpectrum` |
| --- | --- |
| Theorem 1, exact individual ranges and common spine witnesses | `equal_spectra`, `common_witness` |
| Theorem 2, pointwise sandwiched statistics, common witnesses and cardinality | `sandwiched_spectrum`, `simultaneous_spectrum`, `spectrum_mem`, `card_spectrum` |
| Lemma 3, refinement of a varied multiset of powers of two | `grow_blocks` |
| Lemma 4, assembly into a spine | `spine_from_blocks` |
| Smallest exceptional range | `spectrum_four` |

`Tree` represents an ordered presentation of a full rooted binary tree. `Same` is the recursive unordered-shape relation. The proofs `Same.leaves_eq`, `Same.j_eq` and `Same.sni_eq` show that the leaf count and both indices descend to tree shapes. The local score specialization is `intermediate_spectrum`, with invariance under daughter exchanges supplied by `no_swap_issue`. Binary-weight subadditivity uses Mathlib's Legendre identity and the factorial divisibility underlying the binomial coefficient. The other steps follow the proof in the draft directly.

From [lean/](lean/), run

~~~sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
~~~

The submission files are at [lean/palomar/SymmetrySpectrum/](lean/palomar/SymmetrySpectrum/). The paired Challenge and Solution contain the same principal statements. In a fresh copy of the Lean project, run the sandboxed comparison with

~~~sh
lake env lake comparator --config=palomar/SymmetrySpectrum/comparator.json
~~~

From [docs/](docs/), run `pdflatex -halt-on-error paper.tex` twice to render the manuscript. [Credits](docs/CREDITS.md)

The independent script `python3 checks/verify.py` checks the individual and shared spectra against all 521,868 rooted binary shapes through 20 leaves. It also scores 7,802 constructed witnesses through 128 leaves as literal trees.

## Independent standard-library proof

[standard-library-proof/](standard-library-proof/) contains a second proof of the same complete-spectrum and intermediate-statistic theorems. Its construction uses strong induction with leaf attachment and uniform cherry expansion, rather than refinement of a multiset of perfect blocks. It uses only Lean 4's standard library, with no external package dependencies, and includes its own [paper](standard-library-proof/docs/paper.pdf), [Lean project](standard-library-proof/lean/), independent checks, and Palomar package. The normal build, strict axiom audit of all 289 library and Solution declarations, and [sandboxed Comparator and NanoDa checks](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46271194919/job/141372267105) pass. The CI result is `judgement: accepted` with NanoDa success; submission and publication are separate steps.
