# Verification record

**Status: Claimed.** The pinned Lean build, local standard-axiom audit and sandboxed default-kernel Comparator passed all 11 finite targets. NanoDa replay remains pending.

## Mathematics and source review

The authoring agent checked the proof against the ordinary matching-history definition, rather than an abstract counting interface. The coordinator independently reviewed the internal-node/edge representation, heap recurrence, balanced hook inequality, literal history injection, and the finite exponent argument.

A separate agent, assigned to a different question, performed an adversarial source review after the dependent-induction parameters in `Trees.lean` were made explicit. It checked the geometric-sum, power and cardinality APIs in the pinned Mathlib sources, the ancestry directions, injection recovery, leaf core, zero stem, the empty history, and the all-`n` transfer. The pinned integration subsequently repaired elaboration in the dependent stem induction, heap counts, and arithmetic transfer.

The library and Solution contain complete proof terms/tactics without intentional `sorry`, `admit`, new axioms, `unsafe`, or `native_decide`. The Challenge alone has the 11 intended proof holes. The Challenge imports `HistoryGrowth.Defs`, which imports Mathlib and introduces definitions and finite instances; it does not import the proved project targets. Solution theorem headers agree with the Challenge targets. The audit in `lean/scripts/Audit.lean` reports only `propext`, `Classical.choice`, and `Quot.sound` for all 11 library and 11 Solution declarations.

The release is pinned to `leanprover/lean4:v4.37.0-rc1`; the Mathlib lockfile pins commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The integration build and both exports used that exact Mathlib commit.

## Independent executable checks

`python checks/verify.py` passed with these exact checks:

| Check | Coverage |
|---|---:|
| Non-plane binary shapes, one through eight leaves | 48 |
| Candidate actual ancestral-edge maps examined | 41,204 |
| Heap count / hook lower-bound instances | 336 |
| Actual maps obtained by the explicit injection | 350 |
| Balanced core sizes | 1 through 128 |
| Uniform construction-bound instances | 896 |
| Exact-integer exponent-transfer instances | 9 |

The direct verifier enumerates assignments to actual internal species edges and applies both history axioms. Its comparison with the established dynamic-programming recurrence checks the implementation against a distinct definition. The injection verifier enumerates bounded core labelings, constructs their maps in the larger stem tree, verifies history validity, and detects duplicate images. The transfer tests use exact integers at and just above explicit thresholds, including a weaker `r=2` boundary sanity check; the theorem itself is stated for `r≥3`.

The small maxima are `1, 1, 2, 5, 14, 42, 138, 462` for one through eight leaves. Exact examples on 15, 31, 63, 127, 255 and 511 leaves were compared to lodgepoles of the same orders. The stored results include all integer counts. These checks corroborate but do not prove the universal statements.

## Paper and formalization boundary

Every numbered theorem and lemma has an explicit target in `THEOREM_MAP.md` and `checks/targets.json`. The formalized main statement is the finite certificate valid for every `r≥3` and every `n≥(4r)^r`, together with the universal map-count upper bound. The logarithmic limit is the elementary asymptotic interpretation of these finite statements; no separate real-analysis `Tendsto` declaration is claimed. The additional `n log n − n log log n − O(n)` display is obtained by substituting a particular core/stem size into the same uniform bound, as shown in the paper.

Literature-derived background comparisons, references, numerical benchmarks and verification disclosures are not presented as new Lean theorems. The prior factorial upper bound is attributed but not used as an imported premise.

The manuscript PDF was rebuilt from the verified source with Tectonic. The exact test results and official v0.4 metadata were revalidated against the package.

## Handoff

The package supplies pinned project files, Challenge/Solution, Comparator configuration, metadata, an audit script, exact checks, paper source/PDF and a manifest. Its existence and static validity do not constitute acceptance by Palomar. The sandboxed default-kernel Comparator accepted the local exports of the named Challenge and Solution theorems. The replay used a scratch copy of the Comparator configuration with NanoDa disabled. The distributed configuration still enables NanoDa.
