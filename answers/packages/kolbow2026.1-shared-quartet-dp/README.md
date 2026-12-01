# One shared dynamic program for all quartet concordance factors

**Question:** `kolbow2026.1` — expected quartet CF computation without repeated network copies and quartet reductions.

**Status: Claimed**, as a draft mathematical algorithmic answer. The pinned Lean build, all 19 target audits, and both Comparator kernels pass; the exact formal boundary appears below and in the paper. No Palomar submission or acceptance is claimed.

## Result

A single table indexed by four labelled vertex locations computes **all expected quartet concordance factors in O(V⁴) arithmetic operations and O(V⁴) scalar storage**, where V is the number of network vertices. Each state has at most four continuation terms. The result allows arbitrary network level, any number of reticulations, parallel parent arcs and the correlated exchangeable inheritance model NMSC(ρ), including its independent and common-inheritance endpoints. When V=O(n), this matches the order of the explicit quartet output size.

Before the first merger, store only the four singleton-lineage locations. After a merger, the quartet split is already determined. A descendant-first vertex schedule permits every quartet to reuse the same continuation values. The network itself is never copied or pruned.

This is an arithmetic complexity and correctness result. The exact-rational Python implementation is a reference implementation; empirical speed relative to SNaQ, Julia integration and a production floating-point implementation remain open.

## Files

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Executable evaluator](src/quartet_dp.py) and [example network](checks/example_level2.json).
- [Independent full-genealogy oracle](checks/verify.py), [topological-schedule audit](checks/schedule_audit.py).
- [Lean definitions](lean/SharedQuartet/Defs.lean), [complete proof source](lean/SharedQuartet/Main.lean).
- [Independent Challenge](lean/palomar/SharedQuartet/Challenge.lean), [Solution](lean/palomar/SharedQuartet/Solution.lean), [Comparator configuration](lean/palomar/SharedQuartet/comparator.json), [metadata](lean/formalization.yaml).
- [Verification record](VERIFICATION.md), [research and priority screen](RESEARCH.md), [Palomar instructions](PALOMAR.md).
- [Checked source archive](submission/source.zip), [manifest](submission/manifest.json) and [rebuild script](checks/package.py).

## Run

```sh
python3 src/quartet_dp.py checks/example_level2.json
python3 checks/verify.py
python3 checks/schedule_audit.py
python3 lean/scripts/check_sources.py
```

Python uses only the standard library. Node numbers must be parent-before-child. Each `survival` entry is exp(−t) for its parent arc; rational strings produce exact results. Omit `rho` for ordinary independent lineage inheritance. Nodes can list the same parent twice when their two incoming population arcs are parallel.

## Verification boundary

The Lean development proves the concrete finite parent-array recurrence, actual location-update descent and closure, local stochasticity, finite-depth stabilization, existence and uniqueness, exact V⁴ state count and the 4V⁴ continuation bound. It also proves finite first-pair clade persistence, complementary-pair split identity and the uniform-vector consequence of exchangeability. The independent Challenge has 19 literally matching targets and copied canonical definitions.

The paper separately derives the recurrence from the conventional NMSC population-edge construction. Continuous-time stochastic-process construction, process exchangeability, root suppression and commutation of incomparable population operations are not formalized as Lean probability theorems. The RAM cost interpretation and Python implementation are not formally verified or extracted. These are explicit boundaries, not assumptions asserting the desired result.

All 34 original library theorem headers are unchanged. Definition bodies are unchanged, with four required `noncomputable` annotations. Proof repairs normalize finite indices, establish equality of continuation functions and update the strong-induction case name. All 19 independent targets pass the pinned build and actual axiom extraction; Comparator accepts the solution with both Lean and NanoDa kernels. The complete audit in `lean/scripts/FullAudit.lean` covers 286 project/Solution declarations and finds only `propext`, `Quot.sound` and `Classical.choice`. The Challenge alone has 19 intentional holes. `checks/verification.json` records the executed checks; the source checker validates structure without rerunning Lean.

## Prior work

General network CF computation, ancestral configurations, first-merger arguments, correlated inheritance and recursive network reductions are existing work. The proposed advance is reuse of one fixed-graph four-location table across **all** leaf-quartet inputs, with an explicit O(V⁴) bound. The source record compares the algorithms of Yu et al. (2012, 2013), Ané et al. (2024), Kolbow et al. (2026), and Cummings et al. (2026). Historical priority remains provisional after a bounded primary-source search.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI Codex prepared the mathematical draft, implementation, Lean source and package; a coordinating agent independently audited the schedule and derivation. Specialist human review remains pending. Apache-2.0, as in the repository license.
