# An eleven-moment certificate for clocklike phylogenetic mixtures

Question: **`matsen2008.4`** (Matsen, Mossel and Steel, 2008).
Status: **partial; new all-parameter subfamily and explicit robust certificate**.

The exceptional six-taxon pairs share split `123|456`. The original pair has cherry pairs
`(12,56)` and `(13,46)`; the competing pair has `(13,56)` and `(12,46)`.
The paper proves that **every positive two-class CFN mixture on the original pair, with both
roots on the central edge, is distinguishable from every positive clock mixture on the
competing pair, including arbitrary competing root positions**. An observable sufficient
condition covers a potentially larger family. This is a uniform result, without genericity
exceptions inside the central-root source family.

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean definitions](lean/ClockMixture/Defs.lean), [algebra](lean/ClockMixture/Algebra.lean),
  [concrete CFN model proof](lean/ClockMixture/Model.lean), and
  [central-root parameterization](lean/ClockMixture/Central.lean).
- [Independent exact checks and certificate CLI](checks/verify.py).
- [Palomar Challenge](lean/palomar/ClockMixture/Challenge.lean),
  [Solution](lean/palomar/ClockMixture/Solution.lean),
  [metadata](lean/palomar/ClockMixture/formalization.yaml), and
  [comparator configuration](lean/palomar/ClockMixture/comparator.json).

## The practical certificate

For even subsets, `q_S` is the expected product of the observed CFN spins in `S`.
Use `L=(q12,q13,q23)`, `R=(q56,q46,q45)`, `z=q16`, and

`S = q1256 + q1346 - q1246 - q1356`.

The certificate consists of seven strict inequalities:

- `q23 < q12` and `q23 < q13`;
- `q45 < q56` and `q45 < q46`;
- `S > 0`;
- `q16 < q23` and `q16 < q45`.

No positive clock CFN mixture on the competing pair can pass. After the published
split-union reduction has reduced the candidates to these two pairs, passing selects the
original pair. These comparisons use **seven pair moments and four fourth-order moments**.

Each two-moment gap tolerates error below half the gap. The score tolerates per-moment
error below `S/4`. The minimum of these seven bounds is a strict common error radius.
A failure to pass is **inconclusive**, not a proof of the competing pairing.

## Why it works

A common central split makes each component's left/right even-moment matrix an outer
product. Molecular clocks make the three pair similarities on each side ultrametric.
The strict minima in the mixed observations force exactly two different rooted triple
types. The four-moment score determines their pairing. A competing unrooted pairing
then forces its cross moment above one of the observed baseline moments, contradicting
the certificate. Four explicit quartet product identities encode this step; root-position
classification is not assumed.

## Paper–Lean correspondence

| Paper result | Independent target(s) |
| --- | --- |
| Theorem 1: exclude every crossed clock mixture | `crossed_certificate_impossible` |
| Theorem 2: every positive central-root source passes | `central_positive`, `central_moments`, `central_certificate` |
| Theorem 3: deterministic error radius | `perturbation_stability` |
| Lemma 4: ultrametric peak support | `peak_support` |
| Lemma 5: factorization and matching | `four_factor`, `score_factor`, `matching_of_score` |
| Lemma 6 and quartet identities | `wrong_quartet`, `crossed_quartets` |
| Proposition 7: larger positive-peak source family | `source_certificate` |

There are **12 matching library/Challenge/Solution targets**. Definitions in the Challenge
are copied verbatim from the theorem-free `Defs.lean`. Proof libraries and Solutions contain
no `sorry`, `admit`, or added axiom declarations; the Challenge has its intentional holes.

**Verification status:** source-reviewed, uncompiled Lean drafts. No Lean elaboration,
compilation, kernel verification, executed axiom audit, Comparator or NanoDa run is claimed.
See [VERIFICATION.md](checks/VERIFICATION.md) for exact checks and review details.

## Reproduction and submission preparation

```sh
python checks/verify.py
python checks/verify_sources.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The first two commands were run. The Lean commands are supplied for a later compilation
and audit; they were not run here. The pinned toolchain is Lean `v4.37.0-rc1`, with Mathlib
commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` in the manifest.

For exact certificate evaluation, `python checks/verify.py --input data.json` accepts
`L`, `R`, a 2-by-2 `M`, and `z`, using integers or rational strings. A full 3-by-3 matrix is also accepted; only its upper-left block is used. The supplied `checks/example.json` contains exactly eleven moments. It returns
seven exact gaps, the strict error radius, and whether the competing clock pair is excluded.

The complete archive and instructions are in [SUBMISSION.md](SUBMISSION.md); [RESEARCH.md](RESEARCH.md) records the selection and stopping boundary.

Palomar files follow the Fischer fixing-taxon reference layout and v0.4 metadata schema.
They are prepared for submission review, not claimed to have been submitted or accepted.

## Prior work and selection

The original source is [Matsen–Mossel–Steel (2008)](https://doi.org/10.1007/s11538-007-9293-y),
Section 3.2.1 and Theorem 28. [Hollering–Sullivant (2021)](https://doi.org/10.1016/j.jsc.2020.04.012)
already proved generic CFN two-tree topology identifiability for at least six leaves.
The contribution here is the uniform source family and explicit strict certificate, not
that prior generic theorem. Targeted primary-source searches found no earlier version of
this eleven-moment all-parameter certificate; exhaustive novelty or priority is not claimed.

Before selecting this question, `allman2010.3` and `durden2019.3` were excluded because
repository PRs #10/#16 and #27 already covered them. A short symbolic exploration of
`allman2010.1` found no new topology theorem and was parked. The present package contains
one question only.

## Remaining boundary

The source roots may not move arbitrarily into end cherries in the present theorem.
The full all-root clock-mixture problem remains open here. No extra rate variation may
be mixed within either class: its shared rate generally destroys the moment factorization,
and the exact checks include a counterexample to that extension. Arbitrary reversible
models and a general all-taxon reconstruction algorithm are also outside this package.

The finite Lean model is the explicit CFN Fourier polynomial parameterization and the
necessary ultrametric pair-similarity condition. The classical independent-edge-flip
interpretation, clock interpretation via negative logarithms, and published split-union
reduction are credited background; no separate CTMC probability-space formalization is
claimed. The reference program is independently checked, not fully refined into Lean.
