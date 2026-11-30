# Counting balanced-transversion invariants on arbitrary rooted trees

**Question:** `fu1992-construction.1` — theoretical, algebraic, 1992.

**Outcome:** an exact count for every rooted binary shape, an algorithm that uses one merge per internal vertex, and a sharp minimum attained exactly by rooted caterpillars. This is **rooted partial progress** on the catalogue question. The unknown-root intersection is not counted, and the full Fu–Li source was unavailable for checking the rooting convention of its quoted recurrence.

For the literal six-parameter balanced-transversion model, with independently varying strictly positive edge matrices and arbitrary root distribution, let `S(T)` denote the number of surviving observable tensor coordinates. Then

\[
S(\text{leaf})=4,\qquad S((L,R))=S(L)S(R)-2|L||R|,
\]

and the dimension of the homogeneous linear invariant space is `4^n − S(T)`. There are exactly `n − 1` merges, each using the displayed integer formula. This is an arithmetic-operation statement, not a linear bit-complexity claim.

The sharp minimum is

\[
\dim \mathcal I(T)\geq\frac{2\cdot4^n-6n-2}{9},
\]

with equality exactly for rooted caterpillars. The result counts ordinary nucleotide-pattern relations; the complete proof includes the invertible observable-coordinate map and the literal probability recursion.

## Scope and attribution

The model is the balanced specialization of Nguyen and Speed's proportionally balanced, semigroup-closed transversion family. Their complete basis description is prior work. This package gives a self-contained model-to-basis proof, a scalar counting recurrence on arbitrary rooted shapes, and the sharp caterpillar extremum. Focused source and literature review did not locate these two counting results; the novelty assessment is bounded.

The known rooted quartet dimensions are `54` and `68`, whereas the Fu–Li abstract gives `16` for an unrooted quartet. These are different spaces. No claim is made to resolve the unknown-root count or to correct the recurrence quoted from Fu–Li page 223. See [research notes](docs/research-notes.md).

## Deliverables

| Path | Content |
| --- | --- |
| `docs/paper.tex`, `docs/paper.pdf` | Self-contained six-page paper with all proofs and source limitations |
| `docs/claim-map.tsv` | Every numbered paper result mapped to Lean and Palomar targets |
| `lean/TransversionCount/` | Complete proof draft: literal source model, finite networks, coordinate bridge, count, sharp minimum |
| `algorithm/count_invariants.py` | Dependency-free rooted binary Newick counting utility |
| `checks/verify.py`, `checks/results.json` | Exact symbolic, finite, and direct probability-coordinate checks |
| `lean/palomar/TransversionCount/` | Independent Challenge, Solution, comparator config, v0.4 metadata |
| `submission/package.zip`, `submission/manifest.json` | Self-contained submission bundle and SHA-256 manifest |

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`. Root catalogue and draft-ledger files are unchanged.

## Use the count

```sh
python3 algorithm/count_invariants.py '((A,B),(C,D));'
python3 algorithm/count_invariants.py '(A,(B,(C,D)));'
```

The first returns invariant dimension `68`, the second `54`. The root position is supplied by the Newick nesting. Labels, optional internal labels, and nonnegative branch-length annotations do not affect the count. Every internal node must have exactly two children. Input can also be read from standard input. The parser uses a stack and arbitrary-precision integer arithmetic.

## Verification status

**Source-reviewed, uncompiled Lean proof draft.** No Lean or Lake command was run. No kernel verification, transitive axiom audit, Comparator run, or NanoDa run is claimed. The proof library and Solution have no `sorry`, `admit`, or added `axiom` declarations. The standalone Challenge intentionally has 22 theorem holes.

Independent exact checks passed:

- The literal six-parameter matrix family, seven strictly positive interpolation matrices, and invertible positive root stem.
- All 25 support-merge cases, computed from actual pointwise multiplication and elementary operators.
- All 208,468 word/shape cases through seven leaves, compared against the separate Nguyen–Speed least-common-ancestor witness criterion.
- 596 direct nucleotide-versus-observable conditional-probability columns and tensor inverses.
- The extremal factorization, published quartet/five-leaf values, and sharp equality for all enumerated shapes.

Reproduce the non-Lean checks with:

```sh
python3 -m pip install -r checks/requirements.txt
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
python3 checks/package_check.py
```

The toolchain and exact dependency revisions are pinned. `lean/scripts/Audit.lean` contains the deferred axiom queries for all 22 submission targets. The submission ZIP is prepared but has not been submitted to Palomar.

## Main sources

- Fu and Li (1992), [doi:10.1016/0025-5564(92)90045-X](https://doi.org/10.1016/0025-5564(92)90045-X); [PubMed abstract](https://pubmed.ncbi.nlm.nih.gov/1600286/). Full text unavailable in this research pass.
- Nguyen and Speed (1992), [doi:10.1007/BF00160261](https://doi.org/10.1007/BF00160261); full primary text inspected in [Berkeley Technical Report 301, May 1991](https://digicoll.lib.berkeley.edu/record/85535/files/301.pdf).
- [Catalogue snapshot 0960bcc7](https://github.com/vltanh/phylogenetics-open-questions/blob/0960bcc7ac47dc7e28b8be676aaefecac5665507/questions.tsv).

Prepared 2026-11-29 with OpenAI ChatGPT/Codex assistance (GPT-6 Astra Pro). No external peer review or source-author endorsement is claimed.
