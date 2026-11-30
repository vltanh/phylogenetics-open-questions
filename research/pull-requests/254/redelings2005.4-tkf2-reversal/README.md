# An explicit reversal for TKF2 pairwise alignments

**Question:** `redelings2005.4` — Redelings and Suchard (2005), Remarks, p. 415.

**Result:** a deterministic, linear-time involution on ordinary TKF2 pairwise alignments that exchanges the row sequences, preserves their order and homology, and preserves the exact stationary joint alignment probability after all hidden fragment boundaries have been marginalized. This directly supplies the operator requested in the original question. A general necessary-and-sufficient criterion characterizes the gap-block identities behind the algorithm.

**Draft status:** complete mathematical proof and matching Lean proof source; source-reviewed, **uncompiled**. No Lean kernel verification, compiled axiom report, Comparator run, human peer review, or external Palomar submission is claimed.

## Algorithm

Split the alignment at matched columns. In each intervening gap block, reverse the sequence of insertion/deletion states and exchange insertions with deletions. Swap each matched residue pair. Refill the gap columns from the opposite row **in its original residue order**.

The operator does not need fragment boundaries, branch lengths, or model parameters. It also handles leading/trailing gaps, empty sequences, zero branch length, and the TKF1 limit. Merely swapping the displayed rows is insufficient: at the exact physical parameters `λ=1, μ=2, t=log(2), r=1/2`, the two profiles `ID` and `DI` have probabilities `1/108` and `1/432`.

Run the reference implementation:

```bash
python checks/reverse_alignment.py checks/example.json
```

The input contains two equal-length gapped strings, with `-` denoting a gap and no all-gap columns. The output includes the reversed alignment, its matched-position pairs, and an involution check. The Python function also accepts arbitrary residue tokens.

## Proof and formal scope

The proof establishes four connected facts:

1. A general three-state weighted pair HMM preserves this gap reversal exactly when its two gap self-transition weights agree and its four entry/exit boundary products balance, under a stated nonzero boundary condition. The sufficient direction allows zeros.
2. A literal finite sum over every hidden fragment-boundary mask equals the exact TKF92 letter-level HMM, including its special start and end factors.
3. The concrete continuous-time TKF parameters satisfy the required identities; the flattened HMM path probability, row strings, homology coordinates, and emitted-residue probability are all connected to the operator in Lean.
4. Conditional weights transform by the stationary row-prior ratio. The required equality is an equality of **joint** alignment probabilities.

The continuous-time descendant-family representation of TKF91/TKF92 and the usual reversible-substitution interpretation are cited published background. The formal development does not assume any new model-specific balance or marginalization conclusion. See `COVERAGE.md` for the exact correspondence and `RESEARCH.md` for prior-work distinctions.

## Contents

| Path | Purpose |
|---|---|
| `docs/paper.tex`, `docs/paper.pdf` | Complete six-page draft paper |
| `lean/TkfReversal/` | Concrete model, finite marginal, reversal, and emitted-alignment proof source |
| `lean/palomar/TkfReversal/Challenge.lean` | Independent definitions and 25 exact theorem targets |
| `lean/palomar/TkfReversal/Solution.lean` | Matching solution wrappers |
| `lean/palomar/TkfReversal/formalization.yaml` | Formalization metadata, schema v0.4 |
| `lean/palomar/TkfReversal/comparator.json` | Comparator configuration; no definition holes |
| `lean/palomar/TkfReversal/definitions.json` | Canonical concrete-definition inventory and hash |
| `checks/` | Reference algorithm, exhaustive exact checks, source/schema checks, archive builder |
| `submission.zip`, `submission.sha256`, `MANIFEST.sha256` | Deterministic standalone submission package |

The directory follows the layout of `fischer2025-perfect.3-fixing-taxon-extremum`, with explicit source-review and packaging records added.

## Executed checks

```bash
python checks/verify.py
python lean/scripts/generate_submission.py --check
python checks/source_check.py
python checks/package.py --check
```

The exact checks cover **29,524 profiles**, **3,279 explicitly enumerated fragment marginals**, and **37,449 emitted alignments**, including row order and homology. Another **48** parameter cases check the continuous-time formulas. The PDF was rendered and reviewed. These finite checks supplement the all-length proof.

Lean is pinned to `leanprover/lean4:v4.37.0-rc1`, with Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and a complete pinned Lake manifest. No Lean compiler was invoked, as requested. Palomar targets are deliberately marked `proof-draft`; the challenge's 25 placeholders are intentional, and the solution and proof library contain no admissions or custom axioms.
