# Sharp posterior-mass bounds for alignment-table masks

**Question:** `allison1994.3` (Allison and Wallace, 1994).
**Research status:** partial response in a fixed three-phase pair-HMM.
**Formal status:** source-reviewed Lean draft, **not compiled or kernel-verified**.

A fixed, proper DNA pair-HMM gives `n+1` equiprobable alignments of `A^n` with
`A^n`. Keeping `q` complete histories in an arbitrary DP-table mask requires
at least `q(q−1)/2` paired-emission cells. The bound is attained for every
`1 ≤ q ≤ n+1`. Hence retaining posterior mass `b` requires exactly
`binomial(ceil(b(n+1)), 2)` such cells in the best case. For 1,000 letters and
95% retained mass, the minimum is **451,725 cells**.

This strengthens the geometric-band question to **arbitrary masks**, including
disconnected masks selected with full posterior knowledge. It supplies exact
likelihood and total-variation losses, a bounded-weight-distortion extension,
and the complete finite geometric weight formula away from calibration.

## Exact boundary

The source has three successive phases: left overhang, one paired block, right
overhang. All letters and all paired DNA emissions are positive; several
state transitions are structurally forbidden. The original paper's implemented
one-state model is **not covered**. This is not a general inference-time or
space lower bound: an exact direct sampler for this family runs in linear
output time. No broad resolution of the original question, biological
validation, or exhaustive novelty certification is claimed.

## Files

- `docs/paper.tex`, `docs/paper.pdf`: manuscript, complete proofs, source discussion,
  theorem-to-Lean map, and formal boundaries.
- `lean/PosteriorMask/Defs.lean`, `Main.lean`: raw phase probabilities, actual
  lattice cells, counting proofs, sharp masks, and error/perturbation formulas.
- `lean/palomar/PosteriorMask/`: independent Challenge/Solution, Comparator
  configuration, and official-v0.4 metadata; 25 matching targets.
- `checks/verify.py`: independent rational three-state forward DP, exhaustive
  small mask checks, minimizing-mask routine, and direct sampler.
- `SOURCES.md`: primary sources and bounded literature audit.
- `CHECKPOINT.md`: the still-open original one-state route and rejected alternatives.
- `VERIFICATION.md`: exact checks performed and checks not run.
- `submission.zip`, `SUBMISSION.json`: standalone project archive and SHA-256.

## Reproduce

```sh
python3 checks/verify.py
python3 lean/scripts/sync_package.py --check
python3 checks/package.py --check
# Optional future formal verification, not run for this draft:
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/PosteriorMask/comparator.json
```

The proof library and independent Solution contain no `sorry`, `admit`, new
axiom declarations, or `native_decide`. Challenge holes are intentional.
Static source agreement is not a successful elaboration, axiom audit, or kernel
check. The archive is prepared for Palomar; no external submission or
acceptance occurred.

## Credit and license

The-Anh Vu-Le directed this research. OpenAI Codex (GPT-6 Astra Pro) developed
this construction, proof draft, implementation, and manuscript. No human
line-by-line review is claimed. Apache-2.0; see `LICENSE`.
