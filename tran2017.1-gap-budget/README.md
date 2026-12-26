# Partial — exact gap inflation and a width-preserving replacement

**Question:** `tran2017.1`, theoretical / Heuristic alignment. **Status:** Partial.

Tran and Wallinga ask how to prevent monotonic gap growth and early trapping in their morphing particle-swarm aligner. This directory settles a concrete arithmetic component in the published routine and supplies an executable replacement. Escaping local optima and improving biological accuracy remain open.

## Result

In Algorithms 9/10, a partially merged prefix is morphed toward the **entire** target gap count, while the unmerged suffix survives. Even equal-total endpoints can inflate: `(1,7)` toward `8` at `r=1/2` becomes `(5,7)`, increasing the gap total from 8 to 12.

For positive `k`-run source vectors summing to `M`, `M ≥ k ≥ 2`, with the common parameter described on page 16, the exact maximum is

\[
M+\left\lfloor \frac{a(M-a+1)}{k}\right\rfloor,\qquad
 a=\min(k-1,\lfloor(M+1)/2\rfloor).
\]

It is attained by `(1,…,1,M−k+1)` at `r=a/k`. With independent random calls, the sharp maximum instead is `2M−1`. A single equal-total run is unchanged.

The replacement indexes gaps by **residue slots** and uses cumulative-floor rounding with a carried remainder. It preserves the underlying sequence, exact endpoints and identical inputs, introduces no previously absent gap slots, and rounds each prefix below its rational target by less than one. Two full alignments of widths `W,V` produce a valid alignment of exact width

\[
\left\lfloor ((d-p)W+pV)/d\right\rfloor.
\]

Thus all three stages of Algorithm 13 preserve the largest post-initialization swarm width, provided stored bests come from previous states. This bound is proved for the actual replacement operation and its finite closure. It is not inferred from separate local-block caps.

**Scope:** the replacement changes correspondence geometry, and its inherited-slot restriction may reduce exploration. A mutation/restart mechanism would be needed to create new residue slots. No convergence, optimality, score improvement, biological accuracy or behavior of unretrieved original software is claimed. The original source uses `0 ≤ r < 1`; the replacement deliberately accepts both endpoints `0 ≤ p/d ≤ 1`.

## Files and use

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Exact executable mapping](checks/solver.py), [independent finite checker](checks/verify.py), and [receipt](checks/verification.json).
- [Lean definitions](lean/GapBudget/Defs.lean) and [supplied proofs](lean/GapBudget/Main.lean).
- [Prior-work audit](SOURCES.md), [selection record](SELECTION.md), and [review status](REVIEW.md).
- [Palomar instructions](PALOMAR.md), independent [Challenge](lean/palomar/GapBudget/Challenge.lean), [Solution](lean/palomar/GapBudget/Solution.lean), [metadata](lean/palomar/GapBudget/formalization.yaml), [Comparator config](lean/palomar/GapBudget/comparator.json).
- [Submission archive](submission.zip), [source manifest](MANIFEST.sha256), and [archive hash](submission.zip.sha256).

From this directory:

```bash
python checks/solver.py --demo
python checks/verify.py
python lean/scripts/sync_submission.py --check
python scripts/validate_package.py
```

The CLI also accepts JSON on stdin with `source` and `target` equal-length lists of aligned strings and integers `p,d`. Example:

```json
{"source":["-A-------C","GGGGGGGGGG"],"target":["--------AC","GGGGGGGGGG"],"p":1,"d":2}
```

The output rows are `----A----C` and `GGGGGGGGGG`, both of width 10. Encoding uses `-` for a gap. The sparse mapping takes linear many arithmetic operations in the two run counts; parsing and printing additionally traverse the strings. This is a mapping primitive, not a complete PSO aligner.

## Verification and submission status

The exact checker passed **121,472 source cases, 68 sharp maxima, 3,584 independent-draw cases, 29,052 slot interpolations, 10,500 alignment interpolations, and 1,000 archived-state swarm updates**. Attaining independent-draw witnesses are also checked.

All **26 Lean targets** have proofs in the library and independently replayed Solution. No library/Solution admissions, custom result axioms, `native_decide`, or unsafe declarations are present. Only the Challenge has intentional holes. Mathematical proofs and source correspondence were independently reviewed by agents. **Lean elaboration, kernel verification, axiom audit, Comparator and Nanoda have not been run.** This is a source-reviewed draft, not a certified Lean build. No Palomar submission has been made.

The archive is ready for review and the documented clean-extraction validation workflow. Structural checks cover exact definition/signature replay, v0.4 metadata and archive integrity; they do not establish Lean elaboration. Rebuild with `python scripts/package.py` after any file changes. The package follows `fischer2025-perfect.3-fixing-taxon-extremum` and changes only this question directory.
