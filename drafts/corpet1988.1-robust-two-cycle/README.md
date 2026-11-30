# Corpet's iteration can cycle, even with uniform scores

**Question:** `corpet1988.1`, from *Multiple sequence alignment with hierarchical clustering* (1988), [doi:10.1093/nar/16.22.10881](https://doi.org/10.1093/nar/16.22.10881).

The published alignment–clustering iteration does not always converge. This directory gives two four-sequence counterexamples, a [five-page manuscript](docs/paper.pdf), complete source-reviewed Lean drafts, exact executable checks, and an independent Palomar package. The mathematical scope is the original scoring framework, with exact pairwise initialization specified explicitly.

**Formal status: uncompiled draft.** No Lean elaboration, kernel check, runtime axiom audit, Comparator, or NanoDa run has been performed. The paper and targets are synchronized, and independent exact enumerations confirm the finite witnesses. This is not a claim of machine-certified proof or Palomar acceptance.

## Results

| Result | Precise statement |
| --- | --- |
| Robust counterexample | `BCAAC`, `ABCCC`, `ABABC`, `CABABAC`, with symmetric matrix `[[16,15,1],[15,29,9],[1,9,19]]` and gap cost `13`, alternates between two distinct guide trees. |
| Full parameter neighborhood | The same alignment outputs and strict guide choices persist whenever each of the six substitution scores and the gap cost differs by **less than 4/5**. All scores stay positive. The radius is sharp for preserving every strict comparison of these displayed alignments. |
| Exact initialization | Exact pairwise scores enter the robust example's cycle immediately. Only initial traceback ties occur; tied initial paths have identical score features. Actual progressive merges and guide choices are strict. |
| Uniform scoring | `CCBCAB`, `CCBABC`, `ACABBB`, `ABCA`, with **match 11, mismatch 1, gap 14**, reaches a strict two-cycle after one update from exact pairwise initialization. |
| Consequences | No scalar potential can strictly increase or strictly decrease on every nonstationary update. Reported sum-of-pairs scores alternate **417 ↔ 379** in the robust example, and **164 ↔ 151** in the uniform example. |

The robust cycle uses trees `((0,(2,3)),1)` and `(0,(1,(2,3)))`. The uniform cycle uses `((0,1),(2,3))` and `(((0,1),3),2)`. Indices are zero-based.

The source uses FASTP for initialization. We do not reproduce that historical executable, the current MULTALIN release, or a particular Dayhoff default matrix. The subsequent mathematical iteration itself has strict cycles. Both witnesses use positive symmetric residue scores, the source's fixed profile-row denominator, constant internal gap-opening cost, free terminal gaps, and unnormalized average-linkage scores. Ordinary projected gap-run scoring agrees with the source-path convention on every witness projection.

## Why this question first

A 1988 convergence question has a concrete algorithm to audit and a decisive possible outcome: a strict cycle refutes the general claim. Existing alignment PRs were screened to avoid duplicating parametric alignment, Waterman candidate growth, MST bounds, pseudocount hardness, GeoPIP segmentation, and other prior packages. The first search found a six-row tied example; it was replaced by the strict four-row robust witness and then strengthened to uniform scoring. No conclusion depends on a search that failed to find a counterexample.

Lean takes the recursively defined legal matched-cell language as the algorithm definition. General equivalence with an optimized dynamic-program implementation is not a separate formal theorem; the source recurrence is reproduced and compared independently on both witnesses.

The proof uses finite complete certificates for an unrestricted counterexample, rather than assuming a cycle in an abstract transition system. `Defs.lean` constructs legal matched-cell paths, actual profiles and their projected pair scores, finite maximization, average-linkage clustering, and iteration.

## Run the independent checks

```sh
python3 checks/independent.py
python3 checks/recurrence.py
python3 checks/uniform.py
python3 checks/static.py
```

- The first checker enumerates all legal increasing index subsequences independently of the source dynamic program: **4,531 paths, 4,539 strict comparisons, exact radius 4/5**.
- The second implements the original `S/M` recurrence and reconstructs the same robust witness.
- The uniform checker independently checks **6,612 paths and 6,625 strict comparisons**, then compares with the recurrence implementation.
- The source audit checks all **21 exported statements**, copied definitions, independent Challenge imports, admission-free proof sources, and dependency pins. It does not compile Lean.

## Layout

- `docs/paper.tex`, `docs/paper.pdf`: manuscript and source.
- `lean/CorpetCycle/Defs.lean`: shared definitions, including both input datasets and the actual iterative map.
- `lean/CorpetCycle/Certificates.lean`: exhaustive integer certificates for the robust witness.
- `lean/CorpetCycle/Bounds.lean`, `Maximum.lean`, `Clustering.lean`: certificate soundness and algorithmic bridge.
- `lean/CorpetCycle/Main.lean`: robust cycle, infinite alternation, potential obstruction, score drop, and boundary tie.
- `lean/CorpetCycle/Uniform.lean`: the uniform-score example, including strict guide comparisons.
- `lean/palomar/CorpetCycle/`: independent Challenge, Solution, Comparator configuration, and v0.4 metadata.
- `checks/`: independent enumerator, recurrence, statement checks, and deterministic archive builder.
- `PALOMAR.md`, `VERIFICATION.md`, `SOURCES.md`: submission instructions, audit scope, and source fidelity.
- `submission.zip`: self-contained project snapshot, with `lean/` as its project path.

## Future kernel verification

Lean and Mathlib are pinned to `v4.37.0-rc1`, including exact dependency revisions. With those dependencies available:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/CorpetCycle/comparator.json
```

These commands are supplied for subsequent checking and were not executed here. Independent Challenge holes are intentional specifications; proof libraries and Solution have no theorem holes or new axiom declarations.

## Review and credit

The-Anh Vu-Le directed the research. OpenAI ChatGPT agents developed the witnesses, proof drafts, code, and manuscript; a separate agent independently reconstructed both examples from exhaustive paths and reviewed source fidelity. Another agent reviewed the mathematical and Lean-source correspondence. No human peer review or exhaustive novelty certification is claimed. The methods of Corpet are credited, and the result is a negative answer within their stated scoring domain rather than a claim about biological accuracy.

Apache-2.0; see `LICENSE`.
