# Partial: counting balanced-transversion invariants on rooted trees and across rootings

**Question:** `fu1992-construction.1` — theoretical, algebraic, 1992.

**Status: Partial for the exact catalogue question.** The package gives an exact rooted count, a general count of the weak intersection over **every root edge**, a sharp rooted minimum, and a closed form for the weak count on sequential caterpillars. The full Fu–Li source remains unavailable, so the invariant-space convention behind its quoted recurrence is unverified. No correction of that recurrence or full catalogue resolution is claimed.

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

For the unknown-root weak intersection, an **eleven-state dynamic program** counts words that vanish at every root edge. Each node stores eleven integer counts; a merge accumulates the 121 ordered state pairs. This also uses `n − 1` merges and applies to every binary shape. It gives `16` for quartets, `52` for five leaves, and `198` or `254` for the two six-leaf unrooted shapes.

For the sequential caterpillar with `n` leaves, the weak count is

\[
W_n=\frac{4^{n+1}-18n^3+117n^2-111n-4}{81}.
\]

This is an exact shape-specific formula; no minimum or maximum theorem for the weak count is claimed.

## Scope and attribution

The model is the balanced specialization of Nguyen and Speed's proportionally balanced, semigroup-closed transversion family. Their complete basis description and definition of the weak intersection are prior work. This package gives a self-contained model-to-basis proof, scalar rooted count, sharp rooted caterpillar extremum, eleven-state count across all rootings, and sequential weak-count formula. Focused source and literature review did not locate these counting results; the novelty assessment is bounded.

The known rooted quartet dimensions are `54` and `68`, whereas the weak intersection and the Fu–Li abstract give `16`. Matching this one example does not establish the convention of the full Fu–Li paper. Both precisely defined spaces are counted here; identification with the inaccessible original recurrence remains open. See [research notes](docs/research-notes.md).

## Deliverables

| Path | Content |
| --- | --- |
| `docs/paper.tex`, `docs/paper.pdf` | Self-contained paper with all proofs and source limitations |
| `docs/claim-map.tsv` | Every numbered paper result mapped to Lean and Palomar targets |
| `lean/TransversionCount/` | Complete proof draft: literal models, finite networks, coordinate bridge, both counts, rooted minimum, sequential weak formula |
| `algorithm/count_invariants.py` | Dependency-free Newick utility with rooted and all-rootings weak modes |
| `checks/verify.py`, `checks/verify_unrooted.py` | Exact symbolic checks and independent physical-edge root enumeration |
| `docs/weak-state-table.md` | All eleven states, transition table, acceptance rule, and derivation |
| `lean/palomar/TransversionCount/` | Independent Challenge, Solution, comparator config, v0.4 metadata |
| `submission/package.zip`, `submission/manifest.json` | Self-contained submission bundle and SHA-256 manifest |

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`. Root catalogue and draft-ledger files are unchanged.

## Use the count

```sh
python3 algorithm/count_invariants.py '((A,B),(C,D));'
python3 algorithm/count_invariants.py '(A,(B,(C,D)));'
python3 algorithm/count_invariants.py --scope weak '((A,B),(C,D));'
```

The first two return rooted dimensions `68` and `54`; the third returns the all-rootings intersection dimension `16`. The default fixes the supplied root. In weak mode, the supplied root is a reference for traversing the underlying unrooted tree. Labels, optional internal labels, and nonnegative branch-length annotations do not affect the count. Every internal node must have exactly two children. Input can also be read from standard input. The parser uses a stack and arbitrary-precision integer arithmetic.

## Verification status

**Source-reviewed, uncompiled Lean proof draft.** No Lean or Lake command was run. No kernel verification, transitive axiom audit, Comparator run, or NanoDa run is claimed. The proof library and Solution have no `sorry`, `admit`, or added `axiom` declarations. The standalone Challenge intentionally has 37 theorem holes.

Independent exact checks passed:

- The literal six-parameter matrix family, seven strictly positive interpolation matrices, and invertible positive root stem.
- All 25 support-merge cases, computed from actual pointwise multiplication and elementary operators.
- All 208,468 word/shape cases through seven leaves, compared against the separate Nguyen–Speed least-common-ancestor witness criterion.
- 596 direct nucleotide-versus-observable conditional-probability columns and tensor inverses.
- The extremal factorization, published quartet/five-leaf values, and sharp equality for all enumerated shapes.
- All 121 Lean/Python packet-table entries, 605 boundary transition cases, 1,331 root-rotation cases, and eleven symbolic sequential packet transfers.
- The all-rootings test on 208,468 word/shape cases, independently suppressing the degree-two reference root and enumerating physical graph edges before applying the source LCA criterion.

Reproduce the non-Lean checks with:

```sh
python3 -m pip install -r checks/requirements.txt
python3 checks/verify.py
python3 checks/verify_unrooted.py
python3 lean/scripts/sync_challenge_defs.py --check
python3 checks/package_check.py
```

The toolchain and exact dependency revisions are pinned. `lean/scripts/Audit.lean` contains the deferred axiom queries for all 37 submission targets. The submission ZIP is prepared but has not been submitted to Palomar.

## Main sources

- Fu and Li (1992), [doi:10.1016/0025-5564(92)90045-X](https://doi.org/10.1016/0025-5564(92)90045-X); [PubMed abstract](https://pubmed.ncbi.nlm.nih.gov/1600286/). Full text unavailable in this research pass.
- Nguyen and Speed (1992), [doi:10.1007/BF00160261](https://doi.org/10.1007/BF00160261); full primary text inspected in [Berkeley Technical Report 301, May 1991](https://digicoll.lib.berkeley.edu/record/85535/files/301.pdf).
- [Catalogue snapshot 0960bcc7](https://github.com/vltanh/phylogenetics-open-questions/blob/0960bcc7ac47dc7e28b8be676aaefecac5665507/questions.tsv).

Prepared 2026-11-29 with OpenAI ChatGPT/Codex assistance (GPT-6 Astra Pro). No external peer review or source-author endorsement is claimed.
