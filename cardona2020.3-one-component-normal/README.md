# Extremal one-component normal networks

**Question:** `cardona2020.3`, Cardona and Zhang, *Counting and enumerating tree-child networks and their subclasses*, JCSS 114 (2020), 84–104, [doi:10.1016/j.jcss.2020.06.001](https://doi.org/10.1016/j.jcss.2020.06.001).

**Scope:** a complete characterization and exact count for every `n ≥ 2` with `n − 2` reticulations. The arbitrary-reticulation-count question remains open in this contribution.

## Result

Choose ordinary-leaf labels `a < b`. Remove each reticulation and its leaf child, marking its former parents by that child's label. Every resulting normal core has exactly the form `fork (chain p a) (chain q b)`, where `p` and `q` are independent permutations of the remaining labels. Conversely every such pair gives a completed normal core, and the pair is unique. The count is

\[
\binom n2\bigl((n-2)!\bigr)^2.
\]

| Taxa | Reticulations | Count |
|---:|---:|---:|
| 2 | 0 | 1 |
| 3 | 1 | 3 |
| 4 | 2 | 24 |
| 5 | 3 | 360 |
| 6 | 4 | 8,640 |
| 7 | 5 | 302,400 |
| 8 | 6 | 14,515,200 |

The bijection supplies direct enumeration and a natural uniform sampler by choosing the ordinary pair and both permutations uniformly. Lean proves the underlying structure and count, without a probability or machine runtime model.

## Exact formal scope

The library proves the local/global normality equivalence, unique canonical representatives of unordered core isomorphism classes, exhaustive finite enumeration semantics, the one-leaf chain lemma, the two-ordinary-leaf lower bound, complete extremal classification and exact cardinalities.

Labels in the formal model are natural numbers, with ordinary and reticulation labels in separate roles. The all-taxon count uses complementary subsets of the same label set.

The count is independently specified: `objects` filters all core terms within a proved height bound. `mem_objects_iff` proves no matching core is excluded. `objects_two_leaves` identifies this finite set with an injective permutation image. The count is not defined through the desired formula or permutation codes.

The interpretation as network isomorphism classes uses the external folding/unfolding representation of Gunawan–Rathin–Zhang, [arXiv:1812.08569](https://arxiv.org/abs/1812.08569), Theorem 2 (preprint p. 5), equations (1)–(2) on p. 4, restricted to tree-child networks. Zhang's [arXiv:2611.16186](https://arxiv.org/abs/2611.16186), Theorem 3.1, restates this representation. Paper Section 2 spells out the restriction and inverse. This is an explicit external mathematical bridge, not a Lean axiom or a claimed directed-graph formalization.

## Deliverables

- [`docs/paper.pdf`](docs/paper.pdf), [`docs/paper.tex`](docs/paper.tex): draft, proofs, alignment and references.
- [`lean/OneComponentNormal`](lean/OneComponentNormal): independent specification and proofs.
- [`lean/palomar/OneComponentNormal`](lean/palomar/OneComponentNormal): Challenge, Solution, Comparator configuration and metadata.
- [`checks/verify.py`](checks/verify.py), [`checks/results.json`](checks/results.json): independent insertion, actual graph checks and exploratory recurrence.
- [`docs/recurrence-notes.md`](docs/recurrence-notes.md): remaining work for arbitrary reticulation counts.

## Verification

[GitHub Actions run 46271194919](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46271194919), on source commit `08c1c2284580c013ee44fc52f9f5ebd2002dde6f`, completed the full Lean library and Solution build, the strict audit of all **315 declarations**, statement/definition synchronization, and the independent combinatorial checks. Every audited declaration uses only `propext`, `Classical.choice`, and `Quot.sound`.

The clean, sandboxed Palomar Comparator also **accepted all nine targets** in [job 141372266921](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46271194919/job/141372266921). Statement comparison and axiom checks succeeded, and both the Lean and NanoDa kernels accepted the proofs. This is verification of the submission package; the package has not been submitted to Palomar or independently reviewed by a human.

## Reproduce

Lean and Mathlib are pinned to `v4.37.0-rc1`.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge.py --check
```

The proof library and Solution contain no `sorry`, additional axiom or `native_decide`. The statement-only Challenge deliberately has proof placeholders and imports no project theorem. Its definitions and statements are generated from the library. The accepted Comparator configuration permits only `propext`, `Quot.sound` and `Classical.choice`.

From this directory:

```sh
python3 checks/verify.py
python3 checks/verify.py --json
python3 checks/verify.py --count 8 6
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=docs docs/paper.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=docs docs/paper.tex
```

The default checks compare 29 profiles by independent insertion. They separately compare all extremal cores through four reticulations with the permutation description, fold all 618 cores into actual directed graphs, and verify degrees, acyclicity, tree-child and one-component conditions, and absence of shortcuts. Finite checks supplement the unrestricted Lean theorem.

## Remaining question and provenance

The general recurrence's finite checks pass, but its labelled decomposition, cardinality compression and verified efficient implementation remain unfinished. It is excluded from the paper's proved results and the Palomar Challenge.

The literature check included Cardona–Zhang (2020), Zhang (2019), Fuchs–Huang–Yu (2022), Fuchs–Steel (2025), and Zhang's November 2026 preprint. The latter counts unrestricted one-component networks without the normality condition. No blanket novelty claim is made.

An OpenAI Codex research agent prepared the argument, Lean, checks and manuscript, with parent-agent source and scope coordination. No independent human or source-author review has occurred. The package is prepared for repository review and has not been submitted to Palomar.
