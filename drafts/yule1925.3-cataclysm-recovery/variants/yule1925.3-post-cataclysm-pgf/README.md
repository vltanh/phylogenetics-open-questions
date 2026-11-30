# Exact post-cataclysm genus-size recovery

**Status: Claimed (mathematical solution; Lean draft not compiled).**

Question [yule1925.3](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions.tsv), Yule (1925), Section IV p. 60. Find the distribution of genus sizes after an independent species-survival catastrophe and subsequent evolution. The original Section III convention is normalized expected genus counts.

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

The Lean scope is exactly the algebraic PGF/count and event identities, not a formal construction of the continuous-time branching process. The stochastic identities and integral derivations are in the paper. No Lean compilation was requested or performed; the solution is not kernel certified. A challenge with intentional holes and matching standalone solution are provided. The proof and exact rational formulas were inspected; the central rational identities were also checked by symbolic cancellation. No PDF rendering or external submission was performed.

The result addresses the original mathematical question in its frequency convention. It does not claim finite-population uniform sampling equivalence, resolution of yule1925.2's unspecified refitting criterion, or priority over all literature.
