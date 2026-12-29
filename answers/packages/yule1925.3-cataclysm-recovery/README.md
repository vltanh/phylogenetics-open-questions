# Genus-size distributions after a species-level catastrophe

**Claimed (mathematical result).** Catalogue `yule1925.3`, Yule (1925), pp. 59–60. Yule asks for the distribution after recovery from independent species extinction. The empirical fitting question `yule1925.2` is separate.

Let x be the odds (mean minus one) of a positive geometric genus-size law, p the independent per-species survival probability, and y=exp(st)-1 the subsequent pure-birth odds. The genus survives with probability w=p(1+x)/(1+px), and its recovered conditional law is geometric of odds px+y+pxy. Reweight and push forward the pre-shock mixing measure, then add the exact new-genus cohort mixture. The resulting pgf and every size frequency are explicit for all finite pre- and post-shock times, positive p, and arbitrary finite sequences of shocks. The statistic is the ratio of expected counts. Finite-age Yule populations lie in the geometric-mixture class and so are covered at every finite age. Recovery to the no-shock limiting law is at most exp(-gt) in total variation.

## Manuscript and fidelity

- [Manuscript LaTeX](docs/paper.tex): original question, literature, exact formulas, full mathematical derivation, repeated shocks, recovery bound.
- [Lean library](lean/YuleRecovery/Main.lean): exact kernel, mass, averaging-functional PGF equality, TV inequality.
- [Palomar challenge](lean/palomar/YuleRecovery/Challenge.lean) and [solution](lean/palomar/YuleRecovery/Solution.lean): identical theorem statements; [Comparator config](lean/palomar/YuleRecovery/comparator.json), [metadata](lean/palomar/YuleRecovery/formalization.yaml).
- [Exact arithmetic regression](checks/verify.py): 192 PGF identities and 288 independent truncated coefficient sums with proved error bounds; all passed on 30 Nov 2026.
- [Prior-art audit](docs/prior-art.md).

The pinned Lean build and local axiom audit passed for four library theorems and their four Solution counterparts. The independent Challenge contains four intentional target holes. The manuscript supplies the stochastic-process and cohort-intensity derivations and coefficient extraction. Comparator and NanoDa validation are pending.

## Canonical results and duplicate submissions

The primary [geometric-mixture formula from #482](docs/paper.tex) covers Yule's finite-age model. [#483](variants/yule1925.3-post-cataclysm-law/) extends the generating function to arbitrary positive-integer initial size laws. [#485](variants/yule1925.3-catastrophe-recovery/) gives the unnormalized genus-count recurrence.

| Duplicate | Common result | Retained checks and formulation |
| --- | --- | --- |
| [#486](variants/yule1925.3-genus-recovery-pgf/) | Finite-age geometric recovery from #482 | Six audited targets and 300 rational checks |
| [#487](variants/yule1925.3-exact-recovery/) | Arbitrary initial law and forgetting bound from #483 | Six audited targets and 1,750 exact checks |
| [#495](variants/yule1925.3-post-cataclysm-pgf/) | Direct generating function from #483 | Nine audited targets, an unshocked-baseline formulation, and an event contraction bound |
| [#496](variants/yule1925.3-catastrophe-recovery-pr-496/) | Finite-age recovery and mixture bound from #482 | Four audited targets, 5,184 rational checks, and an explicit truncation bound |

Each proof and its executable checks stay in its variant directory. The numbered PR archive preserves each submission's original files.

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

The LaTeX manuscript compiled locally. The [prior-art audit](docs/prior-art.md) describes the choice of model and related work.
