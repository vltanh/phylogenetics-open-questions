# Exact greedy anchor selection

**Partial answer to dialign-p.1.** For an output with b maximal runs of identical decisions, the ordered scan takes b parallel consistency rounds. A round checks feasible prefixes or individual additions. The bound permits polylogarithmic depth for polylogarithmically many runs. The reference implementation is `greedy_runs` in [anchor_kernel.py](checks/anchor_kernel.py). Supply an ordered pool map to distribute the feasibility tests.

Schmollinger et al. (2004) proposed parallelizing DIALIGN's fragment sorting and
consistency calculations. This package gives a limit on preserving the exact
ordered greedy output. Using DIALIGN's documented user-defined anchor priorities,
deciding whether a specified anchor is accepted is **P-complete**, even when
all sequences use the single letter `A`, every sequence has length at most two,
and every anchor matches just one residue. With maximum sequence length one,
every anchor family is consistent and every candidate is accepted.

The construction represents **every undirected graph** by actual sequence
positions. After a consistent copying prefix, a set of vertex anchors is
consistent exactly when it is an independent set. Every consistent set has an
alignment using only **three columns**, including intermediate greedy states.
The exact graph-to-sequence simulation is the new mathematical content;
P-completeness of ordered greedy independent-set membership is credited to
Cook (1985) and Greenlaw–Hoover–Ruzzo (1995).

## Scope and interpretation

The reduction applies to the strong-anchor selection stage documented in
[Morgenstern et al. (2006)](https://doi.org/10.1186/1748-7188-1-6). Distinct
positive integer priorities realize the prescribed order. It does not establish
that the automatic P-value scoring and pairwise-alignment front end generates
the constructed instance. It does not rule out useful practical parallelism or
different selection rules. No DIALIGN binary or performance benchmark was run.

The paper's P-completeness consequence uses published complexity theory and a
logarithmic-space encoding argument. The Lean library formalizes the main
combinatorial statements and the finite, concrete reduction. It does not
formalize machine models, P, NC, or the published source hardness theorem.

## Contents

| File or directory | Purpose |
|. |. |
| [docs/paper.pdf](docs/paper.pdf) / [paper.tex](docs/paper.tex) | Manuscript with proofs and source boundaries |
| [lean/GreedyAnchors/Defs.lean](lean/GreedyAnchors/Defs.lean) | Literal residues, actual sequence lists, feasibility, explicit prefix and scans |
| [lean/GreedyAnchors/Main.lean](lean/GreedyAnchors/Main.lean) | Reduction with explicit prefix enumeration |
| [lean/palomar/GreedyAnchors](lean/palomar/GreedyAnchors) | Independent Challenge, Solution, comparator configuration, v0.4 metadata |
| [checks/anchor_kernel.py](checks/anchor_kernel.py) | Graph-to-anchor generator and independent residue-DAG consistency kernel |
| [checks/verify.py](checks/verify.py) | Finite diagnostic verification |
| [THEOREM_MAP.md](THEOREM_MAP.md) | Exact numbered-statement correspondence and formalization boundary |
| [SOURCE_AUDIT.md](SOURCE_AUDIT.md) | Repository exclusions, prior work, and novelty searches |
| [RESEARCH.md](RESEARCH.md) | What is established, what remains, and why this question was selected |
| [SUBMISSION.md](SUBMISSION.md) | Reproduction, packaging, and local verification instructions |

## Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The formal reduction proves the copying prefix, independent-set simulation and explicit column witness. P-completeness also requires the external source problem and the reduction encoding argument. The adaptive scan is a manuscript result. The independent checker compares its decisions and accepted list with sequential greedy selection, and the round count with the runs of that output.

```sh
python checks/verify.py --output checks/results.json
python lean/scripts/sync_interfaces.py --check
python checks/static_audit.py
```

To generate a concrete anchor instance:

```sh
python checks/anchor_kernel.py examples/path3.json examples/path3
```

## Main formal submission target

```lean
theorem canonical_target_equivalence {n : ℕ} (H : Graph (Fin n)) (target : Fin n) :
    vertexFragment target ∈ fragmentScan (reductionInput H) ∅ ↔
      target ∈ independentScan H (canonicalOrder n) ∅
```

`reductionInput` constructs its copying prefix explicitly by enumerating finite
directed incidences. `Feasible` means an actual column assignment that increases
along each literal sequence and satisfies each accepted residue-pair equality.
The formal theorem therefore does not assume the graph representation it needs
to prove.

## Submission archive

[palomar-submission.zip](palomar-submission.zip) is the complete prepared source
package. [MANIFEST.sha256](MANIFEST.sha256) and [PALOMAR.sha256](PALOMAR.sha256)
provide payload and archive hashes. See [the proof scope](REVIEW.md).
