# Cycle metrics attain the factor-two BME/TSP gap

**Question:** `fiorini2012.1` — Fiorini and Joret, *Approximating the Balanced Minimum Evolution Problem* (2012), Section 4.3. The journal numbers the conjecture **4.4**; the accessible arXiv v1 numbers it **4.3**.

**Mathematical status: Claimed. Formalization status: Partial, source-reviewed and uncompiled.**

For the shortest-path metric of the unit `n`-cycle, this draft proves

\[
\frac{\operatorname{OPT}_{\mathrm{BME}}}{\operatorname{TSP}}\longrightarrow 2.
\]

Here BME uses **twice the usual Pauplin length**, exactly as in Fiorini–Joret. Thus `TSP = n`.

The more general result is a uniform bound on the total positive deficit below cut weight two in **any pairwise incompatible split family**. For every integer `h ≥ 0`,

\[
C(n,h)=3h+4+n/2^h,
\qquad
2n-2C(n,h)-[n\text{ odd}]\le \operatorname{OPT}\le2(n-1).
\]

Taking `h` near `log₂ n` gives an explicit logarithmic additive error. A weighted extension supplies lower certificates for nonnegative cut metrics whose splits come with a coloring into incompatible classes. The exact finite-`n` cycle optimum and all optimal topologies are not established.

## Why the argument works

Chindelevitch, Penn, and Bhatt's October 2026 cut-spectrum theorem describes every BME cut of weight below two: its bichromatic boundary is a path, and its deficit is dyadic. Incompatible cuts have boundary paths through one common tree vertex. Reanchoring there expresses each deficit as the product of the masses of two rooted clades. For a fixed first clade, the possible second clades are disjoint, giving a probability bound. A finite depth estimate bounds all three component-pair groups. Two families of semicircle cuts, plus one singleton for odd `n`, then represent the cycle metric.

The published cut classification is credited, not claimed as new. The new contribution is the common-boundary packing argument and the resulting incompatible-family and cycle-limit bounds. See [source and repository audit](SOURCES.md).

## Deliverables

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean sources](lean/CycleBME/) and [exact statement/scope map](FORMALIZATION.md).
- [26 independent Palomar targets](lean/palomar/CycleBME/Challenge.lean), [Solution](lean/palomar/CycleBME/Solution.lean), [Comparator configuration](lean/palomar/CycleBME/comparator.json), and [v0.4 metadata](lean/palomar/CycleBME/formalization.yaml).
- [Exact graph checker](checks/verify.py), [recorded results](checks/results.txt), and [finite-size certificate CLI](checks/certificate.py).
- [Submission instructions](SUBMISSION.md), deterministic submission archive, and SHA-256 manifest.

## Verification and limits

The mathematics and structural bridges were reviewed by a separate agent. Exact finite checks use literal adjacency-list trees, path distances, edge-deletion boundaries, and descendant clades; no floating-point solver is used. The formal draft has explicit proofs and contains no admissions in the library or Solution. Challenge placeholders are intentional.

**Lean compilation, kernel replay, executable axiom audit, Comparator, and NanoDa were not run.** The formal targets cover finite clade packing, the new compatibility and reanchoring steps, quantitative deficit aggregation, weighted score certificates, and the limit implication. The ordinary-tree-to-clade representation, application of the published cut classification, actual split-family partition, and semicircle decomposition remain paper-level bridges. In particular, the conditional numerical limit theorem must not be described as a fully formalized graph-theoretic solution. Every premise is listed in the [scope map](FORMALIZATION.md).

```sh
python3 checks/verify.py --optima
python3 checks/certificate.py 10000
python3 lean/scripts/sync_interfaces.py --check
# Future kernel verification:
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The Comparator configuration is ready for the Palomar verification environment. This Mathlib-only project does not vendor or install a Comparator executable; use that environment's current invocation with the included configuration. No Comparator invocation was executed here.

The package is prepared for submission; no external submission, acceptance, author endorsement, or human peer review is claimed. The-Anh Vu-Le directed the work. OpenAI Codex (GPT-6 Astra Pro) developed the argument, proof draft, checks, and manuscript. Licensed under Apache-2.0.
