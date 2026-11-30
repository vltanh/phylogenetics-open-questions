# Original CASTLES: exact balanced-quartet inconsistency and bias classification

**Question:** `castles.4` (Tabatabaee et al., 2023).  
**Status: Claimed (solved).** Statistical consistency of original CASTLES is refuted.

The CASTLES-Pro authors already identified Taylor-approximation underestimation.
This package strengthens that observation with an exact analysis of the original
2023 quartet implementation. Its complete **raw** branch-length vector is
inconsistent at **every strictly positive balanced quartet** under independent,
error-free metric gene trees, even with the correct supplied species topology.

The internal branch alone has a complete bias classification. Along every
positive direction `(a,b) = lambda*(a0,b0)` of below-root mutation rates, with
the root rate and coalescent lengths fixed, there is one positive threshold:

- Below the threshold, the internal branch is overestimated.
- At the threshold, the internal branch is correct but some terminal branch is wrong.
- Above the threshold, the internal branch is underestimated.

The proof derives the actual almost-sure sample limit using the strong law for
matching indicators and indicator-weighted edge lengths. It accounts for the
topology pseudocount, the internal fallback, and eventual well-defined source
arithmetic. It then rules out convergence **in probability** to the true vector.
It does not infer inconsistency merely from equal population means.

## Read and reproduce

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Model and implementation scope](docs/SCOPE.md).
- [Prior-work screening and review record](docs/REVIEW.md).
- [Complete Lean source](lean/CastlesBias/Main.lean).
- [Independent Palomar Solution](lean/palomar/CastlesBias/Solution.lean).
- [Submission instructions](SUBMISSION.md).
- [Exact and numerical check results](checks/results.json).

Python 3.11 or later is sufficient; dependencies are listed in
[checks/requirements.txt](checks/requirements.txt). The population diagnostic
and archive checker use only the standard library.

```sh
python -m pip install -r checks/requirements.txt
python -B checks/verify.py
python -B checks/population.py checks/example.json
python -B lean/scripts/sync_submission.py
python -B checks/source_audit.py
python -B checks/package.py
python -B checks/archive_audit.py
```

The exact checker replays 25 actual Kingman histories and verifies all ten
conditional means. It checks six symbolic bias identities and five output
expressions extracted from the pinned author-code AST. Rational intervals
certify 972 positive parameter points, 972 internal-bias thresholds with
persistent terminal error, and 1,944 comparisons on either side of the thresholds.
The 972 additional NumPy author-code replays are explicitly floating point.

## Concrete counterexamples

Use `s=t=log(2)`, root rate `c=1`, and four terminal lengths equal to 30.

| Below-root rates | True internal SU length | Population internal output | Exact guaranteed error |
|---|---:|---:|---|
| `a=b=10` | 13.8629436112 | 5.2489614670 | Underestimation greater than `221/30` |
| `a=b=1/10` | 0.1386294361 | 0.5545466129 | Overestimation greater than `9/50` |

The author quartet code assigns raw terminal outputs directly. The paper's
negative-terminal replacement cannot repair these internal-branch witnesses.
For an additional, explicitly defined lower-clipping rule `max(floor, tip)`,
the complete inconsistency theorem remains valid whenever all true tips exceed
the floor. Boundary points at the floor are not classified.

## What is and is not claimed

**Claimed (solved):** the literal original consistency question is answered
negatively, with a stronger classification throughout the positive balanced
model. Recognition of deterministic Taylor bias is credited to CASTLES-Pro.

The package does not assert inconsistency of CASTLES-Pro, cover every larger-tree
implementation path, or settle full metric-gene-tree identifiability. Those
are separate questions. The companion `castles.5` moment-fibre result and its
reused history checker are credited; its conclusions are not used as an
unproved shortcut to the present sampling theorem.

## Verification boundary

The paper and Lean source are agent-reviewed **drafts**. Lean compilation,
kernel verification, runtime axiom audit, Comparator and NanoDa have **not**
run. The proof library and independent Solution contain no proof admissions
or new axioms. Only Challenge contains intentional target placeholders.
Source equality and metadata audits do not establish elaboration.

The continuous-time Kingman derivation of the one-gene expectations and their
integrability is explicit published background, independently checked by the
history replay. The new IID-to-estimator convergence and inconsistency
application itself has complete Lean proof bodies.

Author: The-Anh Vu-Le. Prepared with ChatGPT using OpenAI Codex. No independent
human review, original-author endorsement or external Palomar submission is claimed.
Original work is Apache-2.0; the pinned author-code snapshot retains its MIT license.
