# Minimal cubic choices for homogeneous binary paths

**Question:** [`eriksson2004.3`](../../questions.tsv), the exact cubic part of the homogeneous binary path ideal.

**Status:** research manuscript, source-reviewed Lean proof draft, and prepared Palomar package. Lean has **not** been compiled or kernel checked.

## Result

For a path on $n\ge3$ observed binary vertices, there are exactly $2n-4$ necessary cubic multidegrees. Each relevant cubic fibre has two quadratic components. Any one bridge between them can be selected, independently in every fibre. Combined with the published spanning theorem of Hara–Takemura (2011) and the standard toric fibre criterion, this gives exactly $2n-4$ cubics in every minimal binomial generating set, and classifies all possible cubic portions.

Put $L=n-1$ and $p(s)=\lfloor s/2\rfloor+1$. The number of cubic portions, up to sign and after normalizing nonzero coefficients, is

\[
\left(\prod_{s=0}^{L-2}p(s)\right)^4.
\]

| Vertices | Required cubics | Possible cubic portions | Individually indispensable cubics |
|---:|---:|---:|---:|
| 3 | 2 | 1 | 2 |
| 4 | 4 | 1 | 4 |
| 5 | 6 | 16 | 2 |
| 6 | 8 | 256 | 0 |
| 7 | 10 | 20,736 | 0 |
| 8 | 12 | 1,679,616 | 0 |

These counts concern the cubic portion of a binomial basis, not arbitrary polynomial generating sets or choices of lower-degree generators. No individual cubic is indispensable once $n\ge6$, although every minimal basis still needs $2n-4$ cubics.

The model has four independent transition parameters, no initial-state parameters, and all path vertices observed. It does not impose stochastic row-sum equations.

## What is new and what is external

Hara–Takemura already proved generation in degrees at most three, using a family explicitly described as not necessarily minimal. This draft refines that presentation by determining every necessary cubic fibre, its two component sizes, every minimal bridge choice, and the resulting enumeration and indispensability threshold. The exact complete classification was not located in targeted primary-source searches; publication priority still needs independent review.

The numbered theorem in the paper is the finite graph minimality theorem. Its interpretation as minimality of full binomial generating sets is a separately labeled algebraic application of the published fibre criterion. That general criterion is cited, not re-proved in Lean.

The polynomial replacement identity is proved in the draft for the ring on **all original word variables**. `full_selected_ideal_eq` is unconditional: replacing the full sliding family by arbitrary selected bridges preserves the presented ideal. `full_path_selected_eq_kernel` accepts the explicitly named argument `hHT : HaraTakemuraSpanning K L`, the published theorem identifying that presentation with the full kernel. The package declares no axiom for this input and does not claim a new proof of the 2011 theorem. See [scope and source notes](docs/SCOPE.md).

## Files

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- `lean/PathCubics/`: substantive definitions and proof drafts.
- `lean/palomar/PathCubics/`: independent Challenge/Solution, Comparator configuration, and formalization metadata.
- `lean/scripts/`: exact source synchronization and prepared axiom audit.
- `checks/verify.py` and `checks/results.json`: independent exact finite checks.
- [Submission instructions](docs/SUBMISSION.md) and `submission-manifest.json`.

## Verification performed

The exact Python check passed on **488,138 cubic monomials**: all monomials in the distinct-column model for $L=2,\ldots,11$, and in the original word model for $L=2,\ldots,5$. It builds every quadratic fibre graph and checks the complete disconnected-fibre classification, component sizes, disjoint supports, choice counts, and forced bridges. It also checks **61,600** sliding identities through $L=40$ and all **99** no-reverse words for $L=2,\ldots,12$.

Source review checked theorem statements, mathematics, and relevant Mathlib APIs. Independent agents reviewed the pair, fibre, bridge, polynomial, full-word aggregation, and reversal arguments and requested corrections recorded in `docs/SCOPE.md`. Challenge definitions and target headers are synchronized exactly. Metadata is checked against the official v0.4 schema. The final PDF is rendered and visually inspected.

**Not performed:** Lean elaboration, kernel verification, axiom audit execution, Comparator/NanoDa execution, Palomar submission, or external expert review. The expected standard logical basis is `propext`, `Quot.sound`, and `Classical.choice`; no executed audit is claimed. Only the Challenge has intentional `sorry` placeholders.

Run the non-Lean checks from this directory:

```sh
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
```

Lean is pinned to `leanprover/lean4:v4.37.0-rc1`; Mathlib is pinned to commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` in `lake-manifest.json`. No Lean compilation is needed to reproduce the checks above.

## Selection and pivot

The initial route was Eriksson's degree-$n$ broom question, `eriksson2004.4`. It was stopped when repository PR #41 was found to cover that result. The path question was selected to settle the remaining exact cubic minimality after the known 2011 degree bound. The coordinating search screened 267 algebraic/theoretical entries, 242 not already marked as solved by publication, and all 52 PR bodies existing at the start of this pass for duplicate scope.

## Primary sources

- Nick Eriksson, *Toric ideals of homogeneous phylogenetic models* (2004), [author PDF](https://www.nickeriksson.com/pdf/phylogenetic-paper.pdf), [DOI](https://doi.org/10.1145/1005285.1005308).
- Hisayuki Hara and Akimichi Takemura, *A Markov basis for two-state toric homogeneous Markov chain model without initial parameters* (2011), Theorem 3.1 and the sliding moves, [journal PDF](https://www.jstage.jst.go.jp/article/jjss/41/1/41_1_033/_pdf), [DOI](https://doi.org/10.14490/jjss.41.033).

The-Anh Vu-Le; AI-assisted research draft prepared with GPT-6 Astra Pro. No source author has been contacted or represented as endorsing this result.

## Complete submission archive

[palomar-submission.zip](submission/palomar-submission.zip) contains the paper, complete Lean project, checks, license, and a file-by-file SHA-256 manifest. The project directory is `eriksson2004.3-minimal-path-cubics/lean`.

Rebuild and check the archive from this question directory:

```sh
python3 checks/make_submission.py
sha256sum -c submission/SHA256SUMS
```

The archive is prepared for review; no external submission has been made.
