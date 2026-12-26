# How hot must a replica be to cross a phylogenetic likelihood barrier?

Fix sufficiently small $x>0$ in the common-topology Jukes–Cantor mixture of Figure 6. For some $g>0$ the worst-start cold topology mixing time is at least $e^{gbN}/(4kK)$ with exponentially high probability for $N$ sites, $k$ replicas, minimum inverse temperature $b$ and prior factor $K$. Each step permits one TBR or a permutation. Consider a uniform prior on the edge cube and topologies, independent branch redraws, local NNI proposals and direct hot swaps. With polynomially many replicas and inverse-polynomial attempt probabilities, polynomial mixing holds with high probability exactly when $bN=O(\log N)$ for deterministic ladders.

[Question](../../../questions/stefankovic2007-pitfalls.6.json) · [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Population gap](../stefankovic2007-pitfalls.5-jc-spr-tbr/docs/paper.pdf) · [Product escape bound](../mossel2005.1-tempering-barriers/docs/paper.pdf)

The lower bound permits arbitrary within-replica parameter moves. The upper bound requires a specific random-scan kernel. Section 3 gives its proposals and Section 4 treats singular point starts. The convergence rate for the full MrBayes kernel remains open.

## Checks

Run `python3 -B check.py` for the topology obstruction, padded paths and exact detailed balance and refresh tests on a finite JC grid. The grid uses repeated observations and rational weights. The continuous-state argument is in the paper.

Run `python3 -B ../stefankovic2007-pitfalls.5-jc-spr-tbr/checks/verify.py` from this package in a catalogue checkout to reconstruct the constrained coefficients used for the population gap.

## Proof map

Lean proves the cold bias from population patch inequalities, relative frequency control and invariant product trajectories. It checks the five-leaf obstruction, hot-path minorization from the selected proposal integrals, norm contraction under the projection and residual identities, and the warm submeasure estimate. The paper supplies the JC and kernel interpretations, concentration, operator hypotheses, proposal stream and asymptotics. The constrained population gap comes from a separate draft.

From `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The audit covers the library and [Solution](lean/palomar/HotReplica/Solution.lean). The [Challenge](lean/palomar/HotReplica/Challenge.lean) imports definitions and uses statement placeholders for the independent comparison.

| Declaration in `HotReplicaChallenge` | Manuscript or source |
|---|---|
| `fifteen_distinct_encodings` | Section 2, tree encoding and TBR obstruction |
| `peak_cherries` | Section 2, tree encoding and TBR obstruction |
| `peaks_not_adjacent` | Section 2, tree encoding and TBR obstruction |
| `paths` | Section 3, padded NNI paths |
| `temperature_resource_bound` | Section 2, necessary resources |
| `band` | Section 2, relative empirical band and integrated masses |
| `tolerance` | Section 2, relative empirical band and integrated masses |
| `ratio` | Section 2, relative empirical band and integrated masses |
| `barrier` | Section 2, Theorem 1 |
| `acceptance` | Section 3, Lemma 2 |
| `bridge` | Section 3, Lemma 2 |
| `volume` | Section 3, Lemma 2 |
| `normalizer` | Section 3, Lemma 2 |
| `telescope` | Section 4, projection loss |
| `contract` | Section 4, projection loss |
| `discard` | Section 4, initial vectors and proposal slots |
| `proposalBound` | Section 4, initial vectors and proposal slots |
| `rate` | Section 4, exponential norm bound |
| `bias` | Section 4, event discrepancy |
| `shrink` | Section 3, affine transition factors |
| `erasure` | Section 4, expected loss of old vectors |
| `upper` | Section 4, Theorem 3 |
| `refresh` | Section 3, integrated accepted paths |
