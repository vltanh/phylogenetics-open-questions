# Exact compatibility on NJMerge's reachable states

**Question:** `njmerge.3` (Molloy–Warnow, 2019). **Result status: Partial.**

The [draft paper](docs/paper.pdf) proves a worst-case barrier for replacing NJMerge's
pairwise compatibility heuristic with a general exact test. Every pairwise-compatible
quartet profile can occur as an actual NJMerge state starting from **disjoint quartet
constraints**, with a **positive integer strict metric**, **unique Q-minima**, and
**every proposed merge accepted**. Exact compatibility therefore remains NP-complete
on these reachable states.

The original practical-algorithm question remains open. In particular, this does not
prove hardness for one proposed contraction when all preceding states are promised
globally compatible. An exact method could reject an earlier merge. Restricted-overlap,
fixed-parameter and practically fast exact methods remain useful targets.

## Result and certificate

For `m` quartets on `n` taxa, the construction uses `N = 4m` distinct initial leaves
and `L = N − n` contractions. A backwards NJ construction has integer amplitude
`B ≤ (8N)^L`. Adding `3B + 1` to each off-diagonal distance preserves every NJ decision
and produces a strict metric whose distances lie in `[2B + 1, 4B + 1]`.
Thus each metric entry requires `O(N log N)` bits; the reduction has polynomial size.

The source instance can be arbitrary Quartet Compatibility. A polynomial pair check
either rejects a visibly incompatible pair or supplies a profile to the construction.
For a many-one reduction the rejecting branch uses the fixed no-instance
`ab|cd, ab|ce, ad|be`. No separate thin-quartet hardness claim is assumed.

The [example](checks/example.json) starts with those three quartets. Its
[explicit certificate](checks/example-certificate.json) contains a 12-leaf metric
with 45-bit integer entries and seven forced accepted merges ending at the incompatible
five-taxon profile.

## Prior work and selection

[Molloy–Warnow](https://doi.org/10.1186/s13015-019-0151-x) already explain the generic
compatibility obstruction. [Steel](https://doi.org/10.1007/BF02618470) supplies classical
Quartet Compatibility NP-completeness.
[Haws–Hodge–Yoshida](https://doi.org/10.1007/s11538-011-9640-x) already proved realization
of arbitrary NJ joining orders. The contribution proposed here is their combination
with an explicit occurrence-copy reduction through **accepted NJMerge states**, including
a quantitative polynomial-bit metric construction. Priority of this precise combined
statement remains provisional pending specialist review.

The source's always-successful NJMerge-2 strategy is already established in
[TreeMerge](https://doi.org/10.1093/bioinformatics/btz344). It is not rediscovered here.
The [research record](docs/research.md) includes repository-history screening and explains
why older Gent questions were passed over: Moore–Prosser (2008) already supplied the
requested ultrametric propagation, unresolved-fan and conflicting-input extensions.

## Formal draft and verification

The Lean library uses concrete finite binary trees, literal edge-cluster quartet display,
explicit occurrence maps, actual rational Q-matrices and NJ reduction. It proves the
copy-state steps, pairwise tree witnesses, exact endpoint compatibility, pendant invariance,
reverse forcing, arbitrary typed schedules, and finite amplitude bounds.

The [theorem map](docs/formalization.md) identifies the remaining paper-level bookkeeping
and background precisely. NP-completeness of arbitrary Quartet Compatibility is cited
background, not a custom Lean axiom. The source proof does not encode complexity classes,
bit operations, or the five-leaf binary-tree classification used for the fixed no-instance.

**Lean is a source-reviewed, uncompiled draft.** No elaboration, kernel verification,
executed axiom audit, Comparator/NanoDa run, human peer review or external Palomar submission
is claimed. Challenge placeholders are intentional; the implementation and Solution have
no proof admissions or custom axioms. The 11 Challenge and Solution signatures are copied
literally from the library, and the independent Challenge imports only Mathlib.

The exact [verification results](checks/verification-results.json) report:

| Check | Passed |
| --- | ---: |
| All nonempty thin profiles on five taxa | 1,023 |
| Compatible / incompatible profiles among them | 325 / 698 |
| Forced copy identifications | 10,260 |
| Literal graph-tree witnesses for intermediate pairs | 69,120 |
| Independently enumerated quartet-pair tests | 990 |
| Arbitrary prescribed histories / their forced steps | 93 / 708 |
| Rational pendant-score / reduction identities | 6,700 / 11,120 |

## Reproduce

Python 3.10+ suffices for the mathematical checker and certificate generator.
Package metadata validation additionally uses `PyYAML` and `jsonschema`.

```sh
python checks/verify.py
python checks/reachable.py checks/example.json --output /tmp/njmerge-certificate.json
python lean/scripts/sync_targets.py --check
python checks/audit_source.py
python checks/package.py --check
```

For later kernel and Comparator verification with the pinned toolchain:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/ReachableNJ/comparator.json
```

`docs/paper.tex` builds with ordinary `pdflatex` (run twice). Comparator needs its
normal supported sandbox environment. These commands are prepared validation steps;
they have not been executed in this task.

## Palomar package

The [submission guide](docs/submission.md) specifies the project path, pins, metadata,
formal scope, remaining verification and deterministic archive. The package follows
`fischer2025-perfect.3-fixing-taxon-extremum`: `docs/` contains the paper, `lean/` the
proof project and Palomar files, and `checks/` independent checks.

Apache-2.0. The-Anh Vu-Le directed the research; OpenAI Codex developed the draft proof,
source, checker and manuscript. See the metadata for automation and review disclosures.
