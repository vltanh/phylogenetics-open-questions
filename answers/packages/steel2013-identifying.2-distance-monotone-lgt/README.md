# Distance-dependent LGT on four species

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The finite affine updates and limiting inequalities concern ordered rate profiles. The statistical sample-size corollary and the process interpretation require external probability inputs. The fork requires distinguishing triples containing the earlier cherry from the universal later-cherry guarantee. The sharp 3/2 ratio is a sufficient universal condition, not an instance-by-instance necessity claim.

**Question:** `steel2013-identifying.2`
**Partial.** The question concerns both four-taxon shapes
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

- [docs/paper.pdf](docs/paper.pdf) and [docs/paper.tex](docs/paper.tex): paper,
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

## Verification

The independent checker constructs the literal placement chain and compares its probabilities with the reduced evaluator. Exact Taylor bounds certify a negative late-cherry gap at the parameters in the paper.

The CTMC interpretation uses uniformization and approximation. The older three-taxon gap, rooted-triple reconstruction, independent-locus sampling and Hoeffding bound are external inputs.

See [local verification](submission/README.md) for the pinned project and archive.
