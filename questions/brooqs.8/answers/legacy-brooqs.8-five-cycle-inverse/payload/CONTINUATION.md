# November 30 continuation: six components

The original `docs/paper.tex` and `docs/paper.pdf` describe the **five-component** inverse, not the present six-component extension. The complete new manuscript addendum is `docs/six_cycle_addendum.md`. Its main proof derives *global six-contrast injectivity* using a strict monotone three-contrast lemma; the calculator has one quadratic with at most two candidates and exact full-matrix validation.

The new result closes every positive six-component parameter point **with known order and hybrid position**, but leaves `brooqs.8` **Partial** for arbitrary cycle size/noisy inference. No assumption of BROOQS-Spectral consistency is made. The standard NMSC component-quartet reduction is background; the symbolic expansion from all 15 quartets was independently checked. The additional Lean draft and Palomar statements cover the explicit algebraic contrast model, not a formal graph-to-coalescent derivation.

Independent rational test: 3,125 parameter tuples, 6,250 roots, all 3,125 alternative center pairs, and exactly one accepted full reconstruction per input. Exact arithmetic, no floating approximations. Lean compilation, kernel replay and Palomar submission remain unrun.

To reproduce:

```sh
python3 checks/verify_six_cycle.py
python3 code/six_cycle.py examples/six_cycle.json
```

Prior audits screened 402 remote refs and primary literature, including established full-CF identifiability. No earlier compressed six-cycle inverse was located, but priority remains subject to specialist review.

## Later November 30 update — arbitrary positive d ≥ 7

The preceding six-component checkpoint is superseded in scope by `docs/general_cycle.md`, which gives a universal exact inverse for every d≥7, together with the existing five-/six-component results. The new formula uses interior cyclic differences and a strictly positive coefficient of F[0,1]; it is rational for d≥8. The independent exact full-forward tests and 84,080 quartet-partition checks are in `checks/`. This covers the known-orientation **population** problem, not unknown-order noisy inference or unobservable hybrid-incoming lengths. The catalogue question remains Partial.
