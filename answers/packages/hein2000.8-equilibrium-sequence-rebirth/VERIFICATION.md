# Verification record

Research date: **29 November 2026**. This record covers the source review, Lean verification and independent executable checks.

## Mathematical and source review

The research and coordinating agents independently derived the sharp finite-target rate condition, binomial hazard, actual killed-word coefficients, stationary thinning/eigenlaw, nonreversibility and boundary formulas. A separate agent reviewed the concrete subsequence definitions, finite sums, Thinning proof and the three final initial-time kernel lemmas. Pinned Mathlib declarations were inspected for finite binomial sums, `Nat.choose_mul`, exponential identities, differentiation, finite sums and list operations.

Review found and fixed an omitted local instantiation of nonnegative target masses in `prescribedHazard_nonneg`, and the necessary `p≠1` premise in the exponent/hazard identity. Paper and source now share the front-cons score recurrence; complexity includes empty inputs. The implementation uses log-space score accumulation and stable exponential differences.

The pinned Lake build and axiom audit passed for all 99 targets. Local Comparator replay passed in the Lean kernel with NanoDa disabled. The shipped Comparator configuration enables NanoDa. The Challenge has 99 intentional proof holes. A broader audit covered 391 library and Solution declarations and found only `propext`, `Quot.sound` and `Classical.choice`. The proof library and Solution contain no admissions. NanoDa replay and peer review are pending.

## Reproducible independent checks

Commands are run from this question directory.

```bash
python checks/model.py
python checks/subsequence.py
python checks/source_check.py
python checks/likelihood.py checks/example.json
python checks/package.py --check
```

`checks/model.py` passes:

| Check | Cases |
|---|---:|
| Symbolic coefficient / hazard identities | 3 |
| Exact unrelated finite-target laws and mean-rate balances | 80 |
| Full word generators built directly from deletion, substitution and rebirth events, followed by matrix exponentiation | 52 |
| Reference likelihood comparisons with those full word exponentials | 6,400 |
| Generator-level irreversible flow checks | 32 |
| Invalid input rejection | 4 |

The generator cases include nonreversible substitution cycles, zero deletion, zero time, empty words, a one-letter alphabet and arbitrary positive finite length targets. This is an independent event-level check, not merely evaluation of the displayed closed formula twice.

`checks/subsequence.py` passes exact rational enumerations:

| Finite experiment | Cases |
|---|---:|
| Positional selection sum against dynamic program | 32,571 |
| Single-deletion consistency, retaining multiplicities | 32,571 |
| Fixed-length word mass | 1,341 |
| Actual iid-input word identity | 738 |
| Incoming deletion preimages | 255 |
| Binomial thinning/eigen identities | 594 |
| Full actual ancestral-word eigenlaws | 120 |
| Actual killed-word Markov-path factorizations | 18,669 |

These checks verify the enumerated finite cases and reference implementation.

## Independent specification and pins

`checks/source_check.py` passes for **11 proof-bearing/source files, 99 targets and 26 concrete definitions**. It checks exact generation synchronization, forbidden proof tokens, canonical definition digests, unique target names, an independent Challenge importing only Mathlib, and official `formalization.yaml` **v0.4** schema compliance.

- Lean: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- `lake-manifest.json` pins transitive packages.
- Comparator permits only `propext`, `Quot.sound`, and `Classical.choice` and declares no definition holes.

The complete target inventory is `lean/palomar/SequenceRebirth/comparator.json`; the per-statement paper map is the adjacent `formalization.yaml`. Run `lake build` and `lake env lean Audit.lean` from `lean/` to repeat the pinned build and library axiom inventory.

## Paper and archive

`docs/paper.tex` compiles with LaTeX into a **seven-page** paper. All pages were rendered and visually inspected for clipped text, equations and references. The final PDF and TeX are included together. The final build has no overfull boxes or undefined references.

`checks/package.py` creates a deterministic ZIP with an internal SHA-256 file manifest. It excludes Python bytecode, build intermediates, Git metadata and Lean build caches. Running it with `--check` reconstructs the archive in memory and checks exact bytes. `submission.sha256` records the archive digest.

The example likelihood is `0.01373243151283601`; its no-whole-rebirth posterior is `0.9671996136055327`. Numerical output is floating point, not a certified rounding enclosure.
