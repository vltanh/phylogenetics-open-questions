# Exact inheritance intervals for logDet anomalies

**Question:** `rhodes2025.6` — which network structures admit logDet anomalies, and how common can they be?

**Status: Partial.** This answers the literal ultrametric binary `3₂` case under Jukes–Cantor, with a specified mixture of common and independent inheritance. The scoped finite-parameter phase diagram is **Claimed**, with a manuscript proof and a matching, source-reviewed Lean draft. **Lean compilation and kernel checking have not been performed.** General topology classification and biological prevalence remain open; see [STATUS.md](STATUS.md).

## Result

The seven-vertex network displays only `ab | c`. Write `q` for the probability of the donor parent and `α` for the probability of choosing common rather than independent parental routing at its hybrid. All edge times and pair-coalescence rates are finite and strictly positive.

The explicit first-merger formulas give positive endpoint gaps `E₀,E₁` and curvature `K`. A logDet anomaly occurs precisely when

\[
(1-q)E_0+qE_1-(1-\alpha)Kq(1-q)<0.
\]

- **Exact phase boundary:** an anomaly interval exists iff `(1−α)K > (√E₀+√E₁)²`.
- **Complete interval:** with `h=(1−α)K` and `Δ=(h−E₀−E₁)²−4E₀E₁`, its endpoints are `(h+E₀−E₁ ± √Δ)/(2h)` and its length is `√Δ/h`.
- **Sharp correlation threshold:** `α* = 1−(√E₀+√E₁)²/K`. Increasing common routing only shrinks the anomaly interval; `α=1` has none.
- **Quantitative coverage at every fixed clock:** for any `α<1` and `0<ε<1/2`, an explicit finite positive choice of just three rates makes every `q∈[ε,1−ε]` anomalous. The shared and ancestral rates and all clock times stay fixed.

The manuscript gives an example with ages `(1,2,3,4)`, JC Laplace decay `1`, rates `(10⁻⁴,10⁻⁴,10⁻⁴,1,1)`, and `α=1/2`. Its interval is approximately `(0.0041037333, 0.9965791406)`, covering **99.2475% of the inheritance coordinate**. This is conditional on the other parameters, not an estimate of prevalence among random biological networks.

## Paper and formal scope

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Exact coverage map](COVERAGE.md), including background process facts and remaining work.
- [Source and novelty audit](docs/research.md).
- [Selection and parked investigations](SELECTION.md), and [independent source review](REVIEW.md).
- `lean/LogDetAnomalies/`: literal graph, hazard integrals, phase theorem, quantitative construction, and network-distance conclusions.
- `lean/palomar/LogDetAnomalies/`: independent Challenge, matching Solution, Comparator configuration and v0.4 metadata.

The Lean definitions use the actual seven-vertex switching graph and an explicit two-lineage first-merger normal form. Bounded-edge integrals and their estimates are proved; the full stochastic NMSC construction and its sampling-consistency theorem are cited background. The infinite ancestral transform is the standard exponential Laplace transform. No desired anomaly or identifiability conclusion is assumed. The paper and metadata state these boundaries.

Allman, Baños and Rhodes (2022), Proposition 9, already established three-cycle anomalies and the rare-coalescence mechanism. This draft credits that mechanism and its qualitative independent-inheritance implication. Its contribution is the full finite-parameter interval, exact correlated-inheritance threshold, and explicit uniform finite-rate bound. General topology classification and arbitrary GTR mixtures remain open here.

## Reproduce

The evaluator uses Python's standard library:

```sh
python3 checks/evaluate.py checks/example.json
```

Supporting independent checks use SciPy and SymPy:

```sh
python3 -m pip install -r checks/requirements.txt
python3 checks/verify_hazards.py
python3 checks/verify_graph.py
python3 lean/scripts/sync_package.py --check
```

The hazard checker integrates literal first-coalescence paths independently of the evaluator. It reports 720 pair-law comparisons, 96 exact-rational phase cases, and a symbolic contrast identity. The second checker verifies both graph switchings, all seven degrees, 25 exact routing-weight cases, and the literal JC determinant and marginals. Numerical checks do not replace proofs.

For the later formal checking stage, with **Lean / Mathlib v4.37.0-rc1**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/LogDetAnomalies/comparator.json
```

The library and Solution contain no admissions or added axioms. The independent Challenge contains intentional holes. Compilation, executable axiom auditing, Comparator/NanoDa, Palomar submission and human peer review remain pending. The project path for a submission is `rhodes2025.6-logdet-anomalies/lean`.

## Credits

The-Anh Vu-Le directed the work. OpenAI Codex / GPT-6 Astra Pro developed and cross-reviewed the mathematics, Lean draft, independent checks and manuscript. No source-author endorsement is claimed. Apache-2.0, under the repository license.
