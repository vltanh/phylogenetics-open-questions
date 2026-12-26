# Distance-dependent LGT on four species

**Question:** `steel2013-identifying.2`
**Status:** **Partial** overall; **Claimed** scoped results.
**Formal status:** source-reviewed Lean draft, **uncompiled**. No kernel-verification or Palomar acceptance is claimed.

This directory follows the layout of `fischer2025-perfect.3-fixing-taxon-extremum`.
It contains one question's manuscript, formal draft, independent checks, and a
submission bundle. The original request is to analyze both four-taxon shapes
under Steel et al.'s extended LGT model, where a common rate function depends on
time and decreases with phylogenetic distance.

## Results

For the recent interval with four contemporaneous species branches, let
`x >= y >= z >= 0` be the transfer rates associated with the three ancestral
heights, **per ordered species pair**. The rates may vary arbitrarily with time,
subject to measurability and finite integrals. Let `0 < d <= 1` be the matching
triplet gap at height `t1`, after propagating through the older three-lineage
interval, as detailed in the paper.

| Result | Precise scope |
|---|---|
| Caterpillar consistency | Every true rooted triple is uniquely most probable for every integrable monotone distance-dependent profile. |
| Fork's earlier cherry | Its two containing triples remain uniquely most probable without an additional rate condition. |
| Fork consistency | All four triples are uniquely most probable if `2*y >= 3*z` throughout the four-lineage interval. |
| Sharpness | Every constant ratio `1 <= c < 3/2` admits `x=y=c`, `z=1`, a positive recent duration, and an attainable positive older gap with an incorrect most-probable late-cherry triple. |
| Exact phase boundary | For constant `x=y=c`, `z=1`, closed forms give the exact critical older gap separating positive, zero, and negative late-cherry gaps. |
| Exponential decay | On a fixed fork, `f(distance,time)=lambda(time)*exp(-beta*distance)` is sufficient when `2*beta*(t3-t2) >= log(3/2)`, independently of the intensity profile. Caterpillars need only `beta >= 0`. |
| Computable margin | The certified regime has minimum true-versus-rival gap at least `d*exp(-B)`, where `B` integrates `2*x+4*y+6*z+1` over the recent interval. |

The mechanism is a five-coordinate affine generator and an invariant cone for
caterpillars, together with a two-coordinate generator for forks. These
generators are checked against every injective placement of three named gene
lineages among four branches. The formal proof establishes a genuine Poisson
mixture, composition over arbitrary finite epoch schedules, and preservation of
strict positive margins in bounded-mass limits. It does not merely assume an
invariant trajectory or verify matrix signs.

The results do **not** settle arbitrary numbers of species, nor give a structural
necessary-and-sufficient sign criterion for every time-varying fork profile.
The exponential-decay bound is sufficient for a fixed tree; its necessity in
that restricted family is not claimed. `R*` consistency also assumes independent
gene histories under the same rate profile.

## Literature and repository audit

The initial census examined all 286 then-visible PR records, including closed
PRs, and top-level paths across 308 remote refs at repository base
`0960bcc7ac47dc7e28b8be676aaefecac5665507`. No previous question-ID or directory
match for `.2` was found. The audit records this finite search, not a proof of
absence of prior work. See [RESEARCH.md](RESEARCH.md) and
[checks/repository-audit.json](checks/repository-audit.json).

Two nearby questions have important literature answers:

- **`.1` is already solved** by Sand and Steel (2013),
  [DOI 10.1016/j.jtbi.2013.07.002](https://doi.org/10.1016/j.jtbi.2013.07.002):
  standard-model pectinate four-taxon consistency. That theorem is not presented
  as new here.
- **`.4` has a standard/time-only-rate answer** in Yu's 2023 thesis, Theorem
  3.2.1 and Corollaries 3.2.1–3.2.2. The full primary thesis was recovered and
  inspected. This is distinct from distance-dependent majority consistency.

The indexed primary abstract of Kubatko–Linz–Wicke (2026),
[arXiv:2607.14653](https://arxiv.org/abs/2607.14653), concerns constant-rate models
on two and three species; its full text was not accessible during this audit.

## Files and use

- [docs/paper.pdf](docs/paper.pdf) and [docs/paper.tex](docs/paper.tex): draft paper,
  proofs, explicit hypotheses, prior work, and exact formalization boundary.
- `lean/DistanceLGT/{Defs,Algebra,Flow,Sharp}.lean`: mathematical definitions and
  proof bodies.
- `lean/palomar/DistanceLGT/`: standalone Challenge, Solution, Comparator config,
  and official v0.4-compatible metadata.
- `checks/solve.py`: small numerical evaluator for a piecewise-constant profile.
- `checks/verify.py`: independently constructed literal 27-state absorbing
  process, symbolic generator comparisons, profile checks, and exact rational
  anomaly certificate.
- `checks/check_package.py`: definition/type synchronization, source-admission
  scan, metadata/schema and pin checks. This is not a Lean type checker.
- `submission/`: deterministic archive, checksum manifest, rebuild script, and
  submission instructions.

From this directory:

```sh
python checks/solve.py checks/example.json
OPENBLAS_NUM_THREADS=1 python checks/verify.py
python checks/check_package.py
python submission/build.py
```

The numerical dependencies are listed in `checks/requirements.txt`. Epoch JSON
lists run from the present toward the past; the evaluator reverses each list
for backward value propagation. Rates in `recent` require `x >= y >= z >= 0`;
rates in `older` require `close >= far >= 0`. Durations must be nonnegative.
The `lean` epoch lists instead use evaluation order directly. The numerical
evaluator uses floating-point matrix exponentials and is not interval arithmetic.

## Verification performed

The mathematical checker passed:

- 48 exact symbolic literal-placement identities, covering both shapes;
- 592 literal-probability or closed-form comparisons, with maximum observed
  discrepancy `1.887379141862766e-15`;
- 40 independently generated safe fork profiles;
- a rational certificate that the late-cherry gap is below `-1/1000` at
  `c=7/5`, recent duration `1/100`, and older gap `1/10000`.

The writing agent and a separate parent agent reviewed the generator, cone,
uniformization, closed form and sharpness arguments. The supplied Lean files
were reviewed at source level and checked for target alignment and absence of
admissions outside the Challenge. **Lean has not been compiled.** A source/API
review can miss elaboration or tactic errors. No extracted axiom inventory is
reported; `lean/scripts/Audit.lean` is provided for the later kernel-checked run.

The paper's genuinely new deterministic finite-state arguments are represented
in the formal draft. Standard CTMC uniformization and approximation identify
those flows with stochastic histories; the older three-taxon gap, rooted-triple
reconstruction, independent-locus sampling and Hoeffding inequality are credited
background. These are recorded as literature dependencies, not introduced as
formal axioms. No complete measure-theoretic reconstruction is claimed.

## Submission state

The archive is prepared for review and submission, with Lean and Mathlib pinned
to `v4.37.0-rc1` and the full manifest included. Compilation, the axiom audit,
Comparator/NanoDa validation, and external Palomar submission remain unperformed.
See [submission/README.md](submission/README.md) for the exact next steps.

The draft and code were generated with AI assistance and have not received
specialist human review. Authorship attribution is left for the maintainer.
The repository's Apache-2.0 license is included.
