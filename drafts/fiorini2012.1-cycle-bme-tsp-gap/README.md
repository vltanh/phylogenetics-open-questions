# Cycle metrics attain the factor-two BME/TSP gap

**Question:** `fiorini2012.1` — Fiorini and Joret, *Approximating the Balanced Minimum Evolution Problem* (2012), Section 4.3. The journal numbers the conjecture **4.4**; the accessible arXiv v1 numbers it **4.3**.

**Mathematical status: Claimed. Formalization status: Partial, with 26 kernel-checked Lean targets.**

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

Chindelevitch, Penn, and Bhatt's October 2026 preprint classifies BME cuts of weight below two. Displayed splits have weight one. Every other cut below two has a path-shaped bichromatic boundary and a dyadic deficit. Incompatible cuts have boundary paths through one common tree vertex. Reanchoring there expresses each deficit as the product of the masses of two rooted clades. For a fixed first clade, the possible second clades are disjoint, giving a probability bound. A finite depth estimate bounds all three component-pair groups. Two families of semicircle cuts, plus one remaining cut for odd `n`, then represent the cycle metric.

The cut classification comes from Chindelevitch, Penn, and Bhatt. The new contribution is the common-boundary packing argument and the resulting incompatible-family and cycle-limit bounds. See [source and repository audit](SOURCES.md).

## Deliverables

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean sources](lean/CycleBME/) and [exact statement/scope map](FORMALIZATION.md).
- [26 independent Palomar targets](lean/palomar/CycleBME/Challenge.lean), [Solution](lean/palomar/CycleBME/Solution.lean), [Comparator configuration](lean/palomar/CycleBME/comparator.json), and [v0.4 metadata](lean/palomar/CycleBME/formalization.yaml).
- [Exact graph checker](checks/verify.py), [recorded results](checks/results.txt), and [finite-size certificate CLI](checks/certificate.py).
- [Submission instructions](SUBMISSION.md), deterministic submission archive, and SHA-256 manifest.

## Verification and limits

The mathematical argument and structural bridges were independently reviewed. The exact checker reproduced 6,374 cut values, 2,540 clade-pair certificates, and the optimum table through nine leaves using literal adjacency-list trees and exact arithmetic. The Lean library and Solution contain no admissions. Challenge placeholders are intentional.

The pinned Lean build and local Comparator passed all 26 targets. Their axiom dependencies are `propext`, `Quot.sound`, and `Classical.choice`. The targets cover finite clade packing, compatibility and reanchoring, deficit aggregation, weighted score certificates, and the limit implication. The manuscript supplies the tree-to-clade representation, application of the cut classification, split-family partition, and semicircle decomposition for the literal graph theorem. [Exact formal scope](FORMALIZATION.md)

```sh
python3 checks/verify.py --optima
python3 checks/certificate.py 10000
python3 lean/scripts/sync_interfaces.py --check
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Local Comparator replay used the default Lean kernel and a temporary configuration with NanoDa disabled because it was unavailable. The included Palomar configuration enables NanoDa.

The package is prepared for submission; no external submission, acceptance, author endorsement, or human peer review is claimed. The-Anh Vu-Le directed the work. OpenAI Codex (GPT-6 Astra Pro) developed the argument, proof draft, checks, and manuscript. Licensed under Apache-2.0.
