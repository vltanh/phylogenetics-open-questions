# Sampling-consistent similarity rates

**Question:** degnan2005.2, posed in Degnan–Salter (2005), Discussion,
“Generalizations,” p. 35.

**Status:** partial structural result; paper and source-reviewed Lean draft.
**Lean has not been compiled.** No executed kernel, axiom, Comparator, or NanoDa
verification is claimed. The Palomar package has not been submitted.

## Result

Suppose an unmarked genealogy is a time-homogeneous Markov chain that starts
with singleton labels and only merges two blocks at a time. Requiring the
same laws after deleting sampled labels restricts a proposed
similarity-dependent **initial** pair-rate matrix:

> Its positive-rate components must be complete graphs, with one common
> rate within each component and zero rates between components.

The draft establishes the finite generator certificate behind this conclusion.
For three labels with initial rates a,b,c and post-merger rates x,y,z,
pairwise consistency is decided by coefficients through order three.
All zero-rate boundary cases are included. Every positive initial triple
admits second-order matching: x=bc/a, y=ac/b, z=ab/c.
Third-order matching forces all three positive initial rates to agree.
Thus the derivative order is sharp.

Independent Kingman components give the standard stochastic realization of
each permitted kernel; this uses cited background. The result characterizes
initial kernels, not every higher-state transition.

This is **not a complete solution** of the original model-development question.
Fixed-sample models, time-varying hazards, and processes with hidden lineage
types remain possible. Preserving p_uv while changing merging-pair weights,
as the source suggests, is already incompatible with pair sampling
consistency at first order; the draft permits altered two-label rates too.

## Deliverables

- [Paper PDF](docs/paper.pdf) and [LaTeX](docs/paper.tex).
- [Definitions](lean/PairRates/Defs.lean) and [proof draft](lean/PairRates/Main.lean).
- [Theorem correspondence](THEOREM_MAP.md).
- [Source and prior-work audit](SOURCES.md); [research record](RESEARCH.md).
- [Exact matrix recognizer](checks/recognize.py) and [independent checks](checks/verify.py).
- [Palomar Challenge](lean/palomar/PairRates/Challenge.lean),
  [Solution](lean/palomar/PairRates/Solution.lean),
  [Comparator configuration](lean/palomar/PairRates/comparator.json), and
  [metadata](lean/palomar/PairRates/formalization.yaml).
- [Submission archive](submission.zip). After extracting, the Lean project is lean/.

## Checks performed

| Check | Cases |
|---|---:|
| Six-rate choices in {0,1,2,3} | 4,096 |
| Positive second-order calibrations | 125 |
| Symmetric matrices, orders 1–5, rates in {0,1,2} | 59,809 |
| Generator powers for compatible triples | Through order 8 |

The checker uses the **five actual partition states** and matrix multiplication,
independently of the four-state backward-operator proof. Recognition is
checked against all triple constraints and an independent certificate
verifier. Finite checks do not prove the unrestricted result.

Static checks compare shared definitions, theorem statements, target names,
and pins, and scan solution sources for admitted proofs or added axioms.
They do not substitute for elaboration.

~~~sh
python checks/verify.py
python checks/recognize.py checks/example.json
python checks/audit_sources.py
cd docs
latexmk -pdf paper.tex
~~~

## Subsequent Lean and Palomar verification

The project pins Lean v4.37.0-rc1 and Mathlib
31ce06eaadf4a200c0e1407c5f10953cf606b8f8, matching the reference layout.

~~~sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/PairRates/comparator.json
~~~

These commands are supplied for subsequent verification and were **not run**.
The Challenge deliberately contains fourteen theorem placeholders. The
library and Solution contain none. The independent Challenge imports only
Mathlib and repeats the definitions verbatim; the Solution imports the proof
library and states the same fourteen targets.

## Formalization boundary

Every numbered result is represented by the exact finite generator, scalar,
or kernel statement. Standard finite-CTMC matrix-exponential theory and
Kingman sampling consistency are cited background. Stochastic-process
construction, time-inhomogeneous or marked coalescents, and the Python
program's running time are not formalized.

Prepared with OpenAI Codex for the maintainer. No independent human review or
novelty certification is claimed.
