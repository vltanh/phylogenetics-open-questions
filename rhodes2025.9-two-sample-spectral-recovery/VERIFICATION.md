# Verification report

## Completed

- Independent mathematical review of the literal two-lineage recurrence,
  positive edge visibility, spectral-lifetime reconstruction, endpoint
  incidence, inheritance inverse, all-leaf assembly and three-jet argument.
- Independent source review of the spectral and interval-recovery modules;
  cross-review of the literal kernels, chronological persistence and inverse
  modules. The copy of model definitions in Challenge was manually inspected
  for theorem dependencies and declaration/comment boundaries.
- Exact rational enumeration of 12 finite event networks, 72 epochs and
  370 ordered-pair transitions. A separate Prony decoder recovered all
  102 edge intervals and all 30 hybrid parameter pairs. Another 180 rational
  parameter cases included independent and common inheritance endpoints.
- Source audit of eight Lean files, containing 76 library theorem/lemma
  declarations plus 19 matching Solution interfaces. No admissions, custom
  axioms, opaque proof escapes or native-evaluation shortcuts occur in the
  implementation or Solution.
- Independent Challenge/Solution generation and exact source synchronization
  for all 19 selected targets. Challenge imports only Mathlib and has 19
  intentional target holes; copied model definitions have none.
- Metadata validated against the official Palomar v0.4 schema. Lean and
  Mathlib versions agree with the pinned manifest; all nine dependency
  revisions are fixed commit hashes.
- The six-page PDF was generated with LaTeX. All six rendered pages were
  visually reviewed, with no clipped text, overlapping equations or missing
  references. The final build reports no undefined citations or overfull
  boxes.

Commands for the executable checks are in `README.md`. The exact checks use
seed `290911`; they verify instances independently and do not replace the
general mathematical proof.

## Not performed

Lean compilation, kernel replay, executable `#print axioms`, Comparator,
NanoDa, external Palomar submission and human peer review have **not** been
performed. Complete source text and static checks do not establish kernel
acceptance. The metadata's standard-axiom list is the permitted boundary for
a future audit, not the output of an executed axiom audit.

The finite ordered-pair model and chronological histories are explicit. A
separate continuous NMSC probability-space implementation and an external
graph-format parser are not supplied. The paper and `COVERAGE.md` identify
the graph-to-trace interpretation and standard law-to-density reasoning.

## Scientific scope

The result identifies networks within the finite separated constant-rate
class. It is not identification against arbitrary time-varying population
models, a practical finite-sequence guarantee, or a stable estimator. Exact
event-free density access is assumed by the theoretical reconstruction.
The executable decoder handles exact algebraic samples on a supplied epoch;
the verification instances use rational arithmetic.

Novelty assessment is provisional pending expert review. Earlier repeated
sampling examples, correlated inheritance, IICR equivalence and classical
Prony reconstruction are explicitly credited.
