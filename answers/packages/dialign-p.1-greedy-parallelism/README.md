# Exact greedy anchor selection: a sharp length-one/length-two boundary

**Status: Partial for `dialign-p.1`.** The draft claims a complete characterization
of a precise selection kernel. The original request for faster parallel alignment
remains open. **Lean status: source-reviewed, uncompiled draft.** No kernel,
Comparator, NanoDa, or Palomar acceptance is claimed.

Schmollinger et al. (2004) proposed parallelizing DIALIGN's fragment sorting and
consistency calculations. This package gives a limit on preserving the exact
ordered greedy output: using DIALIGN's documented user-defined anchor priorities,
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
logarithmic-space encoding argument. The Lean draft formalizes all numbered
combinatorial statements and the finite, concrete reduction. It does not
formalize machine models, P, NC, or the published source hardness theorem.

## Contents

| File or directory | Purpose |
| --- | --- |
| [docs/paper.pdf](docs/paper.pdf) / [paper.tex](docs/paper.tex) | Five-page mathematical draft with proofs and source boundaries |
| [lean/GreedyAnchors/Defs.lean](lean/GreedyAnchors/Defs.lean) | Literal residues, actual sequence lists, feasibility, explicit prefix and scans |
| [lean/GreedyAnchors/Main.lean](lean/GreedyAnchors/Main.lean) | Proof draft, including a submission target without an assumed prefix enumeration |
| [lean/palomar/GreedyAnchors](lean/palomar/GreedyAnchors) | Independent Challenge, Solution, comparator configuration, v0.4 metadata |
| [checks/anchor_kernel.py](checks/anchor_kernel.py) | Graph-to-anchor generator and independent residue-DAG consistency kernel |
| [checks/verify.py](checks/verify.py) | Finite diagnostic verification |
| [THEOREM_MAP.md](THEOREM_MAP.md) | Exact numbered-statement correspondence and formalization boundary |
| [SOURCE_AUDIT.md](SOURCE_AUDIT.md) | Repository exclusions, prior work, and novelty searches |
| [RESEARCH.md](RESEARCH.md) | What is established, what remains, and why this question was selected |
| [SUBMISSION.md](SUBMISSION.md) | Reproduction, packaging, and future verification instructions |

## Validation performed

The independent checker tests literal residue equalities and a quotient DAG,
rather than using independence as its feasibility rule. Through five vertices:

- 1,100 labeled graphs and 33,867 subset consistency decisions;
- 13,225 separately constructed three-column witnesses;
- 4,578 complete greedy runs, including every vertex order through four vertices;
- 78,488 copying-prefix decisions and 21,237 vertex decisions.

All checks passed. These finite tests support the implementation and catch
modeling errors; they do not replace the unrestricted proof. The proof library
and Solution contain no admissions or custom axioms. Challenge holes are
intentional. Mathematical arguments and Lean sources have been reviewed by
agents; no person has checked the draft and no Lean compilation was performed.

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
provide payload and archive hashes. See [REVIEW.md](REVIEW.md) for the
coordinating review and [SELECTION.md](SELECTION.md) for the batch-wide
previous-work audit. No external submission was made.
