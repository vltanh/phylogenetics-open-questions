# Genus-size distributions after a species-level catastrophe

**Claimed (mathematical result; Lean draft not compiled)** — catalogue `yule1925.3`, Yule (1925), pp. 59–60. The exact original question is the distribution after further evolution following independent species survival. This package does not claim `yule1925.2` (goodness of fit and fitted constants).

Let x be the odds (mean minus one) of a positive geometric genus-size law, p the independent per-species survival probability, and y=exp(st)-1 the subsequent pure-birth odds. The genus survives with probability w=p(1+x)/(1+px), and its recovered conditional law is geometric of odds px+y+pxy. Reweight and push forward the pre-shock mixing measure, then add the exact new-genus cohort mixture. The resulting pgf and every size frequency are explicit for all finite pre- and post-shock times, positive p, and arbitrary finite sequences of shocks. Normalized expected frequencies are the statistic in the original paper, not the expectation of a random ratio. Recovery to the no-shock limiting law is at most exp(-gt) in total variation.

## Manuscript and fidelity

- [Manuscript LaTeX](docs/paper.tex): original question, literature, exact formulas, full mathematical derivation, repeated shocks, recovery bound.
- [Lean library](lean/YuleRecovery/Main.lean): exact kernel, mass, averaging-functional PGF equality, TV inequality.
- [Palomar challenge](lean/palomar/YuleRecovery/Challenge.lean) and [solution](lean/palomar/YuleRecovery/Solution.lean): identical theorem statements; [Comparator config](lean/palomar/YuleRecovery/comparator.json), [metadata](lean/palomar/YuleRecovery/formalization.yaml).
- [Exact arithmetic regression](checks/verify.py): 192 PGF identities and 288 independent truncated coefficient sums with proved error bounds; all passed on 30 Nov 2026.
- [Prior-art audit](docs/prior-art.md).

The Lean solution is a manually inspected, uncompiled proof draft with no written placeholders. The Challenge has intentional sorries. No kernel verification, axiom audit, or Comparator result is claimed. The manuscript's standard stochastic-process preliminaries, birth intensity and coefficient extraction are not formalized; the algebraic statements are the exact ones used in the paper. The Palomar layout follows fischer2025-perfect.3; package is source-complete for that scope, but acceptance is not validated.

## Reproduction

```sh
python3 checks/verify.py
cd docs && latexmk -pdf paper.tex && cd ..
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
# In a Comparator-enabled environment:
lake env lake comparator --config=palomar/YuleRecovery/comparator.json
```

No PDF binary or build receipt is included. The catalogue itself is deliberately untouched in this one-directory PR. See docs/prior-art.md for search boundaries.
