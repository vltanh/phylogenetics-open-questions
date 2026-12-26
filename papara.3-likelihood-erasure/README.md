# Likelihood tie-breaking can erase mismatches in reference alignment

**Question:** `papara.3` (Berger and Stamatakis, 2011). **Status:** partial answer: an exact obstruction and characterization for the all-A reference family. Paper: [PDF](docs/paper.pdf), [LaTeX](docs/paper.tex).

The 2011 paper suggests choosing among equal-score PaPaRa alignments by their maximum-likelihood placement scores. Its defaults charge 3 for either a mismatch or a discarded query base. When discarded bases disappear from the likelihood input, the proposed tie-break can improve its score by removing observations.

For any A/C query order with `a` As, `b` Cs and any reference width `m`, put `K = min(a,m)` and `J = min(b,m-K)`. The draft completely characterizes primary optima:

| Mismatch penalty δ versus discard penalty λ | Retained A bases | Retained C bases |
| --- | ---: | ---: |
| δ > λ > 0 | K | 0 |
| δ = λ > 0 | K | any integer from 0 through J |
| 0 < δ < λ | K | J |

Every listed pair has an explicit gap-free witness; penalized internal reference gaps never occur in a primary optimum. Free reference overhangs are implicit.

At the published equality `δ = λ = 3`, subsequent placement-likelihood maximization retains **K As and no Cs**. This is true at each placement and under optimization over any family of placement parameters satisfying the stated positivity conditions. A query `A C^b` can become a single perfectly matching A; an all-C query can become an entirely missing row.

For an arbitrary finite Jukes–Cantor reference tree with A observed at every site, the conditional probability of a query C is at most `1/4`. Retaining `j` Cs therefore multiplies likelihood by at most `4^(−j)`. The constant is sharp in the closed edge-parameter domain. An explicit null-emission formulation accounts for the discarded observed bases and yields a neutrality identity when the phylogenetic and null C emissions agree.

## Scope and attribution

This concerns the **mathematical all-ties proposal with the 2011 recurrence and discard semantics**. It does not assert that a particular PaPaRa executable produces an all-gap row. Later PaPaRa versions changed their scoring and gap handling. No empirical accuracy improvement, new general joint optimizer, or statistical consistency claim is made. PhyLAT's established joint probabilistic alignment/placement method is credited. See [source audit](SOURCE_AUDIT.md) and [research record](RESEARCH.md).

## Deliverables

- `docs/paper.tex`, `docs/paper.pdf`: five-page manuscript.
- `lean/PaparaErasure/Defs.lean`, `Main.lean`: concrete traces, source scores, full count classification, likelihood and JC proofs.
- `lean/palomar/PaparaErasure/`: independent Challenge, full Solution proof replay, Comparator configuration and v0.4 metadata; **31 targets**.
- `checks/solver.py`: exact count-spectrum solver, explicit witnesses and literal source recurrence.
- `checks/verify.py`: independent trace enumeration, exact recurrence comparisons, rational JC and likelihood checks.
- `submission.tar.gz`: reproducible package with payload manifest, prepared for submission validation.

## Verification

```sh
python3 checks/verify.py
python3 lean/scripts/sync.py --check
python3 checks/make_submission.py
```

Exact checks passed 13,797 source-recurrence instances, 465 independent explicit-trace comparisons (10,211 literal traces), 4,285 JC edge transforms, 3,225 message joins and 2,667 likelihood instances. The coordinating agent separately checked 1,134 recurrence cases with a different positive gap-opening cost. All five manuscript pages were rendered and inspected.

**Lean status: source-reviewed and uncompiled.** No Lean elaboration/kernel run, actual axiom audit, Comparator/NanoDa execution, external Palomar submission, acceptance, exhaustive novelty certificate or human peer review is claimed. The declaration-level proof terms have no admissions or custom axioms. Intentional Challenge holes are separate from the library and Solution.

[SUBMISSION.md](SUBMISSION.md) gives the pending verification commands and exact project/configuration paths. [VERIFICATION.md](VERIFICATION.md) maps the paper to Lean and records the limits.

## Credits and license

The-Anh Vu-Le directed the task. OpenAI Codex drafted the research, paper, Lean source and checks; coordinating-agent review supplied the independent JC-bound argument and separate recurrence tests. No human expert endorsement is claimed. Apache-2.0, as in the repository license.
