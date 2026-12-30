# Symmetry forces refinement of gene-tree means

**Result status: Partial.** This package does not settle the full original question. The unrestricted population refinement conjecture remains open. See [STATUS.md](STATUS.md).

A partial answer to **`miller2015.6`**, Miller–Owen–Provan's 2015 question about whether the species tree refines the BHV Fréchet mean of its gene trees.

## Result

For a rooted tree with branching factors `b₁,…,bₕ ≥ 2`, uniform within each level:

1. A nonempty leaf subset is compatible with every image under the full rooted-tree automorphism group **exactly when it is a source clade**.
2. A weighted tree fixed by those automorphisms has **only source clades and one edge length per depth**. These conditions are also sufficient.
3. Therefore any invariant risk with a unique minimizer, including finite and population squared-distance risks with explicit symmetry assumptions, has a minimizer with no extraneous clades: the source tree refines the mean.
4. If every clade coordinate changes by at most `δ` under these automorphisms, every extraneous edge has length at most `δ`.

This covers **all heights**, all branching sequences, and the matched-parameter MSC on those species trees, including mixtures preserving the same metric-genealogy symmetry. For binary trees it covers every completely balanced `2^h`-taxon topology. The fixed internal locus has `h−1` parameters, so invariant-risk optimization can stay in one source orthant. No polynomial-time risk-evaluation claim is made.

**The unrestricted MSC conjecture remains open.** A generic finite i.i.d. gene-tree sample need not have exact symmetry. Arbitrary demographic asymmetry is not covered.

## Manuscript and exact scope

- [Paper](docs/paper.pdf) and [LaTeX](docs/paper.tex).
- [Statement map](docs/STATEMENT_MAP.md) and [source audit / research checkpoint](docs/SOURCE_AUDIT.md).
- [Formal and computational verification record](docs/VERIFICATION.md).

The new combinatorial classification, actual leaf-relabeling action, invariant-risk bridge, finite-sample bridge, measure-level bridge, level-length classification, and quantitative coordinate bound are written as complete Lean proof drafts. The BHV metric/CAT(0) construction and continuous-time MSC law are cited background. The paper gives the matched-demographic generator-equivariance argument explicitly; it is not claimed to be an end-to-end Lean formalization of the MSC.

Classical permutation-group block reasoning, uniqueness-equivariance, and coalescent exchangeability are credited. The contribution is their concrete hierarchy/fixed-tree characterization and application to this population question, with a source-reviewed proof development and explicit certificates. Exhaustive publication priority is not claimed.

## Reproduce

```sh
python checks/verify.py
python checks/certificates.py --shape 2,2,2 --clade 0,2
python lean/scripts/check_sources.py
python checks/build_submission.py
```

The independent checker compares all nonempty subsets against full automorphism orbits for **11 shapes through nine taxa**: 1,443 subsets, 3,121 automorphisms, 1,352 explicit crossing certificates and tamper rejections, 29 level orbits, and 40 exact-rational approximate-symmetry tree checks. These finite checks support, and do not replace, the all-height proof.

The paper rebuilds with two runs of:

```sh
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=docs docs/paper.tex
```

## Lean and Palomar

Lean and Mathlib are pinned to `v4.37.0-rc1`, matching the requested Fischer reference layout. There are **13 independent targets** in `lean/palomar/SymmetricMean/Challenge.lean`. Challenge imports only Mathlib and copies canonical definitions. `Solution.lean` replays all proof modules in the independent Challenge namespace. `lean/scripts/package_sources.py` regenerates both deterministically; `check_sources.py` checks byte-exact definition/signature correspondence and source replay.

**Status: source-reviewed, uncompiled proof draft.** No Lean elaboration, kernel check, executable axiom audit, Comparator, or NanoDa run is claimed. Implementation and Solution have no `sorry`, `admit`, `axiom`, `unsafe`, or `native_decide`; only Challenge has intentional placeholders.

When machine verification is desired:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SymmetricMean/comparator.json
```

Prepared submission: [palomar-submission.zip](palomar-submission.zip). Project path inside the archive: **`lean`**. Metadata: `lean/palomar/SymmetricMean/formalization.yaml`. The archive includes a SHA-256 manifest. Files are prepared for submission review; **nothing has been submitted to Palomar**.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI ChatGPT developed the argument, wrote the paper and Lean draft, and performed source and computational review; a separate coordinating agent reviewed the mathematical proof and paper–Lean mapping. No human endorsement is claimed. Apache-2.0, inherited from the repository.
