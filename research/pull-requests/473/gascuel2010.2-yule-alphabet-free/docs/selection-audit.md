# Literature and repository selection audit

Question: `gascuel2010.2`, a 2010 open direction on extending Theorem 2.3 to larger alphabets.

1. The original Gascuel–Steel paper, [10.1016/j.mbs.2010.07.002](https://doi.org/10.1016/j.mbs.2010.07.002), was checked for the binary Yule result and the explicit open multistate direction in Section 2.2. Its sharp binary threshold `lambda/mu = 6` is prior work.
2. Gascuel–Steel, *A Darwinian Uncertainty Principle*, Systematic Biology 69 (2020), [10.1093/sysbio/syz054](https://doi.org/10.1093/sysbio/syz054), Theorem 2, proves fixed-height ancestral accuracy tends to one with increasing speciation rate under general positive rate matrices. That result is prior work. It is distinct from a quantitative guarantee uniform in all elapsed times at a finite rate ratio.
3. Heyang Li, *Ancestral Reconstruction: Comparing Majority Rule with Parsimony* (2011 Canterbury report), [primary PDF](https://www.canterbury.ac.nz/content/dam/uoc-main-site/documents/pdfs/d-other/Ancestral%20state%20reconstruction.pdf), Section 2 proves the binary Yule monotonicity (which removes `gascuel2010.1` from fresh candidates). Section **5.2** independently derives symmetric multistate Fitch/Yule differential equations; those are credited. The present contribution is not the existence of those equations but the simple two-event comparison and its nonsymmetric finite-rate all-time bound.
4. Github all-state PR searches for exact ID `gascuel2010.2`, `Yule multistate`, `all-height Yule Fitch`, and `Gascuel Steel` found no previous attempt on this ID. The `Yule multistate` search returned PR #271 on `gascuel2010.3` only. That PR's deterministic small-edge assumption is not satisfied by all Yule trees, whose edges can be arbitrarily long.
5. The repository's homogeneous-binary whole-history PR #459 and multistate complete-tree PR #402 have different target objectives/distributions; no duplicative directory or previous branch is introduced.

Novelty claim is bounded: this package proposes a **simple explicit, alphabet-free finite-ratio sufficient bound that holds for all time**, not the already published fixed-height or binary results. No claim of exhaustive publication priority or author endorsement is made.

**Conditioning boundary:** Probability is under the unconditioned pure-birth Yule random-tree law at each elapsed time. An assertion uniform after conditioning on a particular number of leaves or fixed tree is not proved.
