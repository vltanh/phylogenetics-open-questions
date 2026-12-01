# DIALIGN-T: a calibrated scan objective for consistent fragments

**Result status: Partial.** See [STATUS.md](STATUS.md) for the established result, unresolved part of the original question, and decision to move on.

Question **`dialign-t.1` (Subramanian et al., 2005)** asks for a segment-alignment objective that accounts for consistency when estimating random occurrence. This package gives a constructive, certified answer under an explicit iid null model, together with an exact algorithm and an unrestricted exact-tail hardness boundary.

The source's fragment probability scans entire random sequences. The result therefore handles both the number of compatible placements and the dependence of comparisons that reuse residue letters. It proposes a primitive-comparison statistic and calibrates its full tail; it does not silently retain the original sum of nonlinear fragment weights.

## Main result

A fixed shape records ordered labeled row blocks, actual ungapped fragments, their overlaps, and a consistency witness. Row `i` has input length `L_i`, occupied length `o_i` and `b_i` blocks. Distinct blocks may have zero intervening gaps. Its exact number of compatible placements is

\[
N_H=\prod_i\binom{L_i-o_i+b_i}{b_i}.
\]

Every gap allocation decodes an actual injective placement preserving fragment consecutiveness and row order; different allocations give different placements. With arbitrary finite alphabets, stationary rational row backgrounds and integer substitution matrices, the exact fixed-placement tail `q_H(t)` is computed from column probability-generating polynomials. Each shared letter is summed once. Polynomial-table elimination makes the exponential parameter the induced width of the actual column comparison graph.

The expected number of placements reaching a fixed threshold is **exactly `N_H q_H(t)`**. Consequently `min(1,N_H q_H(t))` is a certified scan bound. For a predeclared finite shape catalogue with positive prior weights `rho_H` totaling at most one, use

\[
p_{\rm adj}(H,g;X)=\min\{1,N_Hq_H(S_H(X\circ\iota_g))/\rho_H\}.
\]

The probability that **any** shape and placement achieve an adjusted value at most `alpha` is at most `alpha`. The score threshold, placement and shape may be selected from the data; the catalogue, background model and prior weights must be fixed beforehand. All shapes inhabit the same physical sequence probability space.

There is a sharp computational limitation: arbitrary graph edges are realizable as consistent length-one DNA fragments in one column. Their match-score tails recover the four-state Potts partition function, hence known hard Tutte values. Exact tails are therefore #P-hard under polynomial-time **Turing reductions**. The new finite encoding and tail identity are formalized; the published Tutte classification and complexity-class framework are cited background.

## What is established, and what remains open

This is an exact first-moment formula, a calibrated bound, and an exact tail computation. It is not an exact scan probability or a proof of better biological alignment quality. The union correction may be conservative. Exact computation can be expensive for large column width or score range. Tighter scan bounds, useful catalogue priors, efficient alignment search, dependent or data-fitted backgrounds, and biological benchmarks remain open.

Two exhaustive DNA examples show that the original fragment product has no universal bias direction:

| Literal fragment system | Actual joint/scan probability | Product of source fragment scan probabilities |
|---|---:|---:|
| Triangle on three one-letter sequences | `1/16` | `1/64` |
| Two ordered one-letter matches on two length-two sequences | `1/16` | `1849/4096` |

The first exposes shared-letter dependence; the second exposes compatible-placement restrictions.

## Files and verification status

- `docs/paper.tex` and `docs/paper.pdf`: complete draft, dated November 29, 2026.
- `lean/ConsistentScan/`: source-reviewed Lean proof drafts, with no admissions or custom axioms.
- `CLAIM_MAP.md`: every numbered paper result mapped to exact declarations, with external background separated.
- `lean/palomar/ConsistentScan/`: independent Challenge, Solution, Comparator configuration and schema-v0.4 metadata.
- `checks/reference.py`: exact rational implementation of literal shape construction, consistency checking, placement enumeration, polynomial-table elimination, tails and bounds.
- `checks/score_shape.py`: usable JSON command-line calculator.
- `SOURCE_NOTES.md`: source, prior-work and question-selection audit.
- `PALOMAR.md`: reproducible validation/submission instructions.
- `submission.zip`: complete reproducible package with SHA-256 manifest.

**Lean has not been compiled.** “Verified draft” here means mathematical/source review and executable finite checks, not elaboration, kernel verification, Comparator execution or NanoDa validation. Those steps remain explicitly unrun. The Challenge's deliberate placeholders are confined to its 27 submission targets; the Comparator also checks 41 substantive definitions. The Solution never imports the admitted Challenge.

The dependency pins are Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The lockfile records all transitive dependencies.

## Run the exact algorithm

From this directory, with Python 3 and no third-party runtime packages:

```sh
python checks/score_shape.py checks/example.json
```

The example has two actual length-two fragments sharing the middle row, with three different row backgrounds. It returns eight compatible placements, elimination width one, fixed-placement tail `25/576`, exact first moment/scan bound `25/72`, and catalogue-adjusted bound `25/36` for prior `1/2`. The independently enumerated actual scan probability is `1037/4608`.

JSON coordinates are zero-based `(row, block, offset)` triples. Background entries are exact rational strings; substitution entries are integers. Each fragment has positive length and stays within its two row blocks. The program canonically orders row pairs, deduplicates repeated comparisons and rejects inconsistent row-order cycles. Every declared block site and internal adjacency must be supported by a fragment. A physical row without fragments may have an empty block list. For the graph reduction, omit isolated covered vertices or leave their physical rows uncovered; their letters integrate out of tails and contribute a factor four each to the partition function.

A JSON `threshold` gives a fixed-threshold scan bound. If it is the score of an observed placement and a valid predeclared catalogue `prior` is supplied, the adjusted output has the adaptive guarantee. Supplying a number alone does not verify those scientific modeling conditions.

## Reproduce the checks

```sh
python checks/verify.py
python lean/scripts/sync_interfaces.py --check
python checks/package_audit.py
```

The independent finite checks passed:

- 63 distinct literal placements, including nonzero slack and adjacent labeled blocks;
- six exact distributions with nonuniform backgrounds, asymmetric matrices and negative scores, compared with direct enumeration;
- 71 graph instances realized as literal fragments, checking the tail-to-partition identity;
- all 512 full-sequence outcomes for an adaptively searched two-shape catalogue, with overlapping placements;
- both bias examples above.

The metadata was additionally validated against the official v0.4 schema. All PDF pages were rendered and visually inspected. These are finite and source-level checks; they are not a substitute for the outstanding Lean kernel check or a biological evaluation.
