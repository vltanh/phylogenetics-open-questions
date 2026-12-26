# Lean statement audit

The four leaves use `Fin 4`. The three named splits specify their two cherries. `fitchCost` minimizes edge changes over the four assignments to the two internal vertices. `AllowedUpdate` requires a maximizing split and encodes retention of the current split on ties. The validation model gives an independent product law on finite label words. The finite training law is multiplied into that same validation law, with its candidate specified by an arbitrary selector. The two-state model sums over latent root states and independent edge flips.

| Paper | Lean |
| --- | --- |
| Lemma 1 | `fitch_by_class` |
| Theorem 1 | `weighted_margin`, `retains_iff`, `one_change` |
| Theorem 2 | `heldout_level`, `training_selected_level` |
| Theorem 3 | `equal_pendant_gap` |

The basin inequality is expressed pointwise over competing splits, equivalent to the maximum form in the paper. The ratio illustration and the uniqueness corollary are consequences of the stated results. The draft gives the finite independent-training statement, which matches finite samples of characters or any finite selector experiment. Its direct fixed-candidate theorem also supplies the pointwise conditional guarantee.

`retains_iff` includes a draft proof. The other six Solution proofs contain `sorry`. Lean compilation and Comparator were deferred. The mathematical statements were checked against the TeX proof and the finite arithmetic checks. The draft adds no axioms.

The-Anh Vu-Le directed the work. OpenAI Codex drafted the proof, checks and Lean declarations. The paper credits the published phylogenetic and character-weighting methods separately.
