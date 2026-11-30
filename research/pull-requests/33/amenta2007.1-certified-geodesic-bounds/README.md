# Certified geodesic bounds from incomplete incompatibility flows

**Question:** `amenta2007.1`, Amenta et al. (2007), *Approximating geodesic tree distance*, Section 7. [Source](https://doi.org/10.1016/j.ipl.2007.02.008).

**Result:** every feasible partial incompatibility flow gives a rigorously checkable lower bound on BHV distance. Together with any proper support path, it gives an exact formula for the remaining squared interval width and a safe relative-error stopping rule. This applies to arbitrary numbers of taxa and support blocks.

**Verification status:** mathematical and source-level audit; the Lean draft is **uncompiled**. The proof library and Solution contain no theorem holes or added axioms. Compilation, kernel checking, axiom auditing, and the Palomar comparator have not been run. The independent Python certificate checks pass. The package has not been submitted to Palomar.

## Main result

For block norms `A_h, B_h`, Euclidean common-factor contribution `c`, and any feasible normalized flows of total values `f_h`, the squared distance lies in

\[
L^2=c+\sum_h(A_h^2+B_h^2+2A_hB_hf_h)
\;\le d_{\rm BHV}^2\le\;
U^2=c+\sum_h(A_h+B_h)^2.
\]

Consequently

\[
U^2-L^2=2\sum_h A_hB_h(1-f_h).
\]

All flows saturated means exact certification. Zero flow recovers the Euclidean lower endpoint. If every `f_h ≥ 1−δ`, then `(1−δ/2) U² ≤ L²`; the coefficient `1/2` is sharp for the reported interval endpoints. The safe stopping condition `U² ≤ (1+ε)² L²` also handles zero distance.

The stronger general theorem allocates two nonnegative energies `x_ij,y_ij` to each incompatible pair, subject only to row/column capacity bounds. It proves

\[
d_C(u,v)^2\ge \|u-v\|_2^2+2\sum_{ij}\sqrt{x_{ij}y_{ij}}.
\]

The proof constructs an explicit Euclidean map that preserves lengths within every compatible orthant. It then bounds every finite path, including paths through additional splits. The lower bound is derived from the actual nonnegative orthant-chain metric; it is not assumed as a certificate field.

## Files and formal correspondence

- [docs/paper.pdf](docs/paper.pdf): main manuscript; [LaTeX](docs/paper.tex).
- [lean/FlowBounds](lean/FlowBounds): definitions, explicit maps, path contraction, flow/allocation constructions, and gap arithmetic.
- [lean/palomar/FlowBounds](lean/palomar/FlowBounds): independent Challenge, Solution, comparator configuration, and metadata.
- [checks/certified_bounds.py](checks/certified_bounds.py): rational partial-flow generator and independent certificate replay.
- [checks/check_certificates.py](checks/check_certificates.py): independent exhaustive proper-support comparison.
- [docs/convex-extension.pdf](docs/convex-extension.pdf): separate mathematical extension giving an exact sparse second-order cone characterization; [LaTeX](docs/convex-extension.tex). Its universal scheduling and strong-duality proof is **outside the submitted Lean scope**.
- [checks/dual_schedule.py](checks/dual_schedule.py): exact rational timed paths supporting that separate extension.

| Main manuscript | Lean declaration(s) in `FlowBounds` |
|---|---|
| Theorem 1 | `allocation_lower_bound` |
| Theorem 2 | `flow_lower_bound` |
| Corollary 3 | `exact_of_saturated_path` |
| Lemma 4 | `normalized_value_le_one` |
| Theorem 5(a–e) | `gap_identity`, `lower_monotone`, `uniform_deficit_bound`, `certified_relative_error`, `balanced_block_sharp` |
| Proposition 6(a–c) | `rotated_cone_weak_dual`, `dual_time_order`, `dual_energy_identity` |

These are the 12 Palomar targets. The manuscript also explains the supporting Gram identity and orthant-chain contraction proved in `Geometry.lean`. The classical equivalence between compatible split families and trees, and Owen–Provan's proper-support upper-path formula, are explicitly cited background and are not reimplemented in Lean.

## Reproduce

From this directory:

```sh
python3 checks/verify.py
python3 lean/scripts/check_package.py
python3 checks/certified_bounds.py checks/example.json --augmentations 1 > /tmp/bhv-certificate.json
python3 checks/certified_bounds.py checks/example.json --check /tmp/bhv-certificate.json
python3 checks/dual_schedule.py --self-check
```

The core check run covers 576 partial-flow certificates against exhaustive proper-support geodesics, a non-cone exact distance of `5`, corrupted-certificate rejection, identical inputs, and rigorous rational square-root enclosures. The separate extension check covers 60 exact rational schedules, an exact energy-`25` optimum, and infeasible-dual rejection. The checked programs are research prototypes, not code extracted from Lean; these finite checks do not replace the general proofs.

The following commands are prepared for future verification and **have not been run**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/FlowBounds/comparator.json
```

Lean and Mathlib are pinned to `v4.37.0-rc1`. The copied manifest pins the same dependency commits as the requested Fischer reference layout. Only Challenge targets contain intentional `sorry` placeholders; Solution does not import Challenge. Submission project path: `amenta2007.1-certified-geodesic-bounds/lean`.

To rebuild manuscripts:

```sh
cd docs
latexmk -pdf paper.tex
latexmk -pdf convex-extension.tex
```

## Original question and remaining work

Owen and Provan already gave an exact polynomial-time algorithm ([2011](https://doi.org/10.1109/TCBB.2010.3)); this package does not claim that algorithm as new. Elementary matching-based lower bounds also predate this work. The advance is a quantified certificate available before maximum-flow completion, its general energy-allocation version, and a reproducible checker. Novelty of the precise formulation still needs independent literature review.

The original request for tighter efficient bounds is advanced, with a useful stopping rule. A better uniform **linear-time** approximation factor, a faster worst-case exact algorithm, and performance on large biological datasets remain unestablished. The exact SOCP characterization is developed in the separate extension note; its new timed-path construction and conic-duality step remain to be formalized. No original question is marked fully solved by this package.

## Credits

The-Anh Vu-Le directed the project. OpenAI agents developed the arguments, draft Lean code, manuscript, and independent certificate implementations, with mathematical and model-boundary review by the coordinating agent. No independent human review, kernel verification, comparator pass, or original-author endorsement is claimed. Apache-2.0, as in the repository license.
