# An explicit family-collision expectation under gene duplication and loss

**The complete mathematical proof chain and all ten Palomar solution statements
compile in Lean, with only the standard axioms.** The draft awaits independent
human review. Actual build, audit, and submission-check status is recorded in
[VERIFICATION.md](VERIFICATION.md).

The target is catalogue question
[`legried2023.10`](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv):
the explicit evaluation of the survival-conditioned ratio expectation isolated
by [Legried, arXiv:2309.01663v3](https://arxiv.org/abs/2309.01663).
The formula evaluates that expectation using rational functions,
logarithms, and dilogarithms. It also supplies an exact rational enclosure with a
geometric tail bound. The [six-page paper](docs/paper.pdf) and its
[LaTeX source](docs/paper.tex) give the derivation and formal correspondence.

## Research selection record

- The 2009 loss/mutation counting question was prioritized for its age and the
  practical value of an exact algorithm that avoids enumerating reconciliations.
- The 2023 collision expectation was chosen as a specific computable obstacle
  in the author's analysis, with an exact evaluation and certified numerical
  method as the intended output.
- A variable-rate consistency direction was set aside because the relevant
  extension is already covered by the
  [existing GDL consistency argument](https://par.nsf.gov/servlets/purl/10326897).
  This does not resolve the separate variable-rate anomaly-zone question.
- That investigation pivoted to the binary PLR triangle question, producing
  fixed counterexamples valid for every allowed weight; its separate package is
  [`sanchez2024.1-binary-plr-triangle`](../sanchez2024.1-binary-plr-triangle).

## The quantity being evaluated

For the species triple `((A,B),C)`, let `N` be the number of ancestral copies at
the first speciation and `X₁,…,Xₙ` their family sizes at the sister-species split.
Conditional on a positive ancestral count, use

\[
\Pr(N=n)=(1-a)a^{n-1},\quad n\ge1,
\qquad
\Pr(X_i=0)=p,\quad
\Pr(X_i=k)=(1-p)(1-q)q^{k-1},\quad k\ge1.
\]

The family sizes are independent before survival conditioning. Write
`S = X₁ + ⋯ + Xₙ` and

\[
R=\frac{\sum_i X_i^2}{S^2},
\]

with `R = 0` when `S = 0`. Given the family sizes, `R` is the probability that
two uniform draws with replacement belong to the same ancestral family.
If `c` is the outgroup extinction probability and `rA,rB` are the terminal
extinction probabilities for the sister species, the survival factor is

\[
(1-c^N)(1-r_A^S)(1-r_B^S).
\]

The target is `E[R | all three species survive]`. All six parameters lie in
`[0,1)`. The calculation keeps the survival factor throughout; it does not treat
the `Xᵢ` as independent after conditioning.

## Formula

Set `b=(1-p)(1-q)` and, for `0 ≤ t ≤ 1`,

\[
A_t=1-atp,\qquad
w_t=q+\frac{atb}{A_t},\qquad
C_t=\frac{(1-a)tb}{A_t^2},\qquad
L_t(z)=\frac{C_tz}{1-w_tz}.
\]

For `w ≠ q`, define

\[
K(q,w,z)=
\frac{2q}{(w-q)^2}\bigl(\operatorname{Li}_2(qz)-\operatorname{Li}_2(wz)\bigr)
-\frac{q+w}{w(w-q)}\log(1-wz).
\]

On the diagonal use `K(q,q,z)=z/(1-qz)`, and put `F_t(z)=C_t K(q,w_t,z)`.
For `t=0`, this is zero. Write

\[
\Delta f=f(1)-f(r_A)-f(r_B)+f(r_A r_B).
\]

The main theorem is

\[
\boxed{\displaystyle
\mathbb E[R\mid\text{survival}]
=\frac{\Delta F_1-\Delta F_c}{\Delta L_1-\Delta L_c}.}
\]

The denominator `Z=ΔL₁−ΔL꜀` is the actual survival probability, and

\[
Z\ge(1-a)(1-p)(1-q)(1-c)(1-r_A)(1-r_B)>0.
\]

The formulas include zero parameter values. In particular, `a=0` means one
ancestral family, so the conditional collision expectation is exactly one.
Distinct sister-species extinction probabilities are allowed.

## Certified finite evaluation

Let `H_M` use only descendant totals `1 ≤ S ≤ M` in the numerator, divided by
the exact denominator `Z`. The tail theorem is

\[
0\le\mathbb E[R\mid\text{survival}]-H_M
\le\frac{C_1w_1^M}{(1-w_1)Z}.
\]

For rational parameters, [`checks/evaluate.py`](checks/evaluate.py) computes
exact rational interval endpoints; floating-point special-function evaluation is
an independent numerical comparison. The paper's example has parameters
`(1/2,1/3,1/4,1/5,2/5,1/2)` and expectation approximately
`0.6552624669916476`.

## Formal scope and statement correspondence

The formal definition starts from the concrete offspring count law. `familyMass`
and `familyMoment` are finite convolutions over independent unconditioned
families, including extinct families. Geometric mixtures are actual infinite
sums over the ancestral count. The definitions of the numerator and denominator
then insert the survival factors explicitly. The closed-form theorem therefore
does not assume the generating-function identity it is intended to establish.

| Mathematical claim | Lean declaration |
| --- | --- |
| Complete closed conditional expectation, Theorem 1 | `conditionalCollision_closed` |
| Closed numerator and denominator | `survivalNumerator_closed`, `survivalDenominator_closed` |
| Raw count-law to positive-total coefficient identities | `positiveMass_closed`, `positiveMoment_closed` |
| Explicit positive lower bound for survival | `survivalDenominator_lower`, `survivalDenominator_pos` |
| Expectation lies in `[0,1]` | `conditionalCollision_bounds` |
| Single ancestral family gives one, Theorem 1 endpoint case | `conditionalCollision_zero_stem` |
| Finite-truncation error, Theorem 2 | `conditionalCollision_tail` |

The continuous-time birth–death process and its published count-law formulas
are outside the formalization. The theorem concerns the explicitly defined
count distribution. It does not establish identifiability of branch lengths,
evaluate every gene-topology probability, or settle the distinct
`legried2023.5` inverse problem. No genealogy-dependent quartet gap is assumed.

## Reproduction and Palomar

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/GDLCollision/comparator.json
cd ..
python3 checks/check_formula.py
python3 checks/evaluate.py
cd docs
latexmk -pdf paper.tex
```

Lean and Mathlib are pinned to `v4.37.0-rc1`. The Palomar Challenge imports only
`GDLCollision.Defs`, the canonical pure model definitions, and states ten theorem goals. Its ten `sorry`
placeholders are intentional; the Solution imports only the proof library and
proves the same declarations. The synchronization script audits the definition-only import boundary
and checks the statements against the library source. The Comparator configuration requests
the Lean and NanoDa checks with only standard Lean axioms permitted.

The submission project path is
`legried2023.10-explicit-collision-expectation/lean`. The package is prepared for
submission checks; no submission, acceptance, or human endorsement is claimed.
The full proof chain, independent Challenge, Solution, and axiom audit passed.
Comparator requires a functioning bubblewrap sandbox; its actual result is
recorded in [VERIFICATION.md](VERIFICATION.md).

## Provenance

The-Anh Vu-Le directed the work. OpenAI Codex derived the formula and prepared
the proofs, implementation, checks, draft paper, and submission package with
parallel agents. This is AI-assisted work awaiting independent human review.
The use of standard birth–death laws, generating functions, and dilogarithms is
acknowledged in the manuscript. No claim of novelty follows from kernel checking
alone.

Apache-2.0, under the repository's [license](../../../LICENSE).

### Submission-check status

All thirteen mathematical modules, Challenge, Solution, and the standard-axiom
audit passed. The complete sandboxed Comparator check also **passed** for all
ten targets, including statement equality, permitted axioms, and both Lean
and NanoDa kernels. See the [accepted report](docs/comparator-ci-report.json)
and [CI job](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46281195449/job/141403523782).
The package is ready for submission; it has not been submitted to Palomar.
