# A six-leaf correction to the pitchfork log-concavity conjecture

**Question:** `choi2020.2` — Random phylogenies.  
**Status: Claimed — source-answered counterexample to the literal conjecture.**  
**Lean status:** all eight Solution targets passed the pinned build and standard axiom audit. Comparator and NanoDa remain pending.

The conjecture recorded in `questions.tsv` says that pitchfork distributions are log-concave for both rooted and unrooted trees under YHK and PDA. The six-leaf unrooted case already contradicts that statement. Equation (2) of [Choi, Thompson and Wu (2020)](https://doi.org/10.1016/j.tpb.2020.02.001) gives

| Model | P(A₆ = 0) | P(A₆ = 1) | P(A₆ = 2) | Log-concavity defect |
| --- | ---: | ---: | ---: | ---: |
| YHK | 1/5 | 0 | 4/5 | 4/25 |
| PDA | 1/7 | 0 | 6/7 | 6/49 |

The required inequality is `p₀ p₂ ≤ p₁²`. Its left side is positive and its right side is zero. Every convex mixture of the two laws has the same obstruction. These probabilities were published in the paper that stated the conjecture. **No new probability law or novel resolution is claimed.**

The conjecture restricted to unrooted trees with **n ≥ 7**, and the rooted cases, remain unresolved by this work. Exact recurrence checks through n = 100 find only the n = 6 exceptions; this is finite evidence, not a proof of the repaired conjecture.

## Deliverables

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Source and repository audit](SOURCES.md), with the precise published evidence and the search scope.
- [Lean definitions](lean/PitchforkCorrection/Defs.lean) and [eight theorem drafts](lean/PitchforkCorrection/Main.lean).
- Independent [Challenge](lean/palomar/PitchforkCorrection/Challenge.lean), [Solution](lean/palomar/PitchforkCorrection/Solution.lean), [Comparator configuration](lean/palomar/PitchforkCorrection/comparator.json), and [formalization metadata](lean/palomar/PitchforkCorrection/formalization.yaml).
- [Exact graph enumeration](checks/verify.py), [results](checks/verification.json), and [static audit](checks/source_audit.json).
- [Submission instructions](SUBMISSION.md), deterministic `submission.zip`, and checksum manifests.

## Paper–Lean correspondence

The concrete model starts with a literal five-leaf binary tree and subdivides each of its seven edges to attach the sixth leaf. A pitchfork is counted by its adjacent cherry vertex and single-leaf vertex. Only the five pendant edges are permitted under YHK; all seven edges are permitted under PDA.

| Paper result | Lean declaration |
| --- | --- |
| Lemma 1: seven literal edge counts | `seven_edge_counts` |
| Proposition 2: YHK and PDA laws | `yhk_six_law`, `pda_six_law` |
| Lemma 3: missing-middle obstruction | `two_point_not_logconcave` |
| Theorem 4: both laws fail log-concavity | `yhk_not_logconcave`, `pda_not_logconcave` |
| Proposition 5: exact defects | `exact_defects` |
| Corollary 6: all convex mixtures fail | `mixture_not_logconcave` |

The paper uses the same finite model and proofs. The graph-theoretic equivalence between the local pitchfork description and three-leaf components after an edge cut is background interpretation; a general theorem of this kind is not formalized. The general YHK/PDA construction and uniqueness of the five-leaf unlabelled shape are also background. Published equation (2) separately identifies the finite law with the random-tree distribution at issue. The independent Python checker uses edge-cut connected components, rather than Lean's local-neighbour definition, and checks their agreement on all generated six-leaf trees.

The Challenge copies the implementation's definitions and eight theorem headers. Its eight `sorry` placeholders are intentional tasks. The implementation and Solution contain no placeholders, custom axioms or `native_decide`. The pinned build and transitive axiom audit also passed.

## Verification and reproduction

Python 3 runs the mathematical checker with the standard library. The static metadata audit additionally needs PyYAML and jsonschema.

```sh
python3 checks/verify.py
python3 checks/audit.py
python3 checks/package.py --check
```

The independent enumeration yields 60 YHK histories with counts `(12, 0, 48)` and 105 PDA histories with counts `(15, 0, 90)`. It checks tree connectivity, binary degrees, every literal edge subdivision, and the recurrence laws through n = 100. The static audit checks copied statements, definitions, dependency pins, metadata schema and source placeholders.

The project pins Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, following the requested reference layout. Later compilation and Palomar commands are recorded in `SUBMISSION.md`; they were intentionally not executed.

## Provenance

The-Anh Vu-Le requested the research audit and package. OpenAI Codex prepared the proof draft, paper and checks. No human review is claimed. The substantive six-leaf probabilities are credited to Choi, Thompson and Wu (2020). The source-reviewed status does not mean the Lean code has been elaborated or accepted by Palomar.
