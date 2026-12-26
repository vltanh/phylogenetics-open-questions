# Exact post-cataclysm genus-size recovery

**Status.** The pinned Lean build and nine Solution axiom checks passed.

Question [yule1925.3](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv), Yule (1925), Section IV p. 60. Find the distribution of genus sizes after an independent species-survival catastrophe and subsequent evolution. The original Section III convention is normalized expected genus counts.

For pre-shock PGF F, survival p, q=1-p, within-genus birth rate s, genus birth rate g, and recovery time t, put v=exp(-s*t), c=exp(-g*t), G_v(z)=v*z/(1-(1-v)*z). If B_t is Yule's original no-shock finite-age PGF, the answer is

    H_t(z) = B_t(z) + c * ((F(q+p*G_v(z))-F(q))/(1-F(q)) - G_v(z)).

This holds for arbitrary positive-integer pre-shock laws, not just the Yule curve. The paper gives explicit coefficients for the original finite-age model, repeated-shock composition and a uniform total-variation recovery guarantee exp(-g*t) toward the limiting Yule--Simon law.

## Contents

- [Draft paper (LaTeX)](docs/paper.tex)
- [Lean solution](lean/palomar/YuleRecovery/Solution.lean) and [Palomar challenge](lean/palomar/YuleRecovery/Challenge.lean)
- [Exact rational regression checks](checks/verify.py)
- [Literature and claim audit](docs/LITERATURE.md)
- [Reproduction and Palomar instructions](lean/palomar/README.md)

| Paper result | Lean theorem |
|---|---|
| Theorem 1, normalized expected count formula | exact_recovery |
| Theorem 1, mass and endpoints | normalized_mass, recovery_endpoints |
| Lemma 1, geometric kernel | geomDen_pos, geom_range, geom_sub, kernel_identity |
| Theorem 2, eventwise stability | event_contraction, event_bound |

The main formula is the [arbitrary-input recovery package](../yule1925.3-post-cataclysm-law/README.md) written relative to the unshocked finite-age law. The paper also gives an explicit time sufficient to achieve a prescribed total-variation error. The nine Lean theorems cover the algebraic PGF, count and event identities using only `propext`, `Classical.choice`, and `Quot.sound`. The manuscript supplies the stochastic and cohort integral derivations. The integration replay passed 1,512 geometric checks, 1,512 count and normalization checks, and 2,401 event stability checks.

The result addresses the original mathematical question in its frequency convention. It does not claim finite-population uniform sampling equivalence, resolution of yule1925.2's unspecified refitting criterion, or priority over all literature.
