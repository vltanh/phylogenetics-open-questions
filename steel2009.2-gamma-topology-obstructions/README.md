# Five-taxon obstructions to Gamma pairwise mimicry

**Question:** `steel2009.2` (Steel, 2009, Section 4). Can the alternative tree in the Gamma pairwise nonidentifiability theorem have any prescribed different topology?

**Result:** No. Positive five-taxon trees with cherries `ab,de` and middle leaf `c` cannot have matching pairwise equal-input Gamma distributions with either `(ac,d,be)` or `(ad,c,be)`, for any distinct positive Gamma shapes and any positive branch lengths. These are the two simultaneous-relabeling classes with no shared cherry. Every larger pair containing either restriction is also excluded.

The proof establishes a stronger scalar fact for every strictly increasing, strictly convex transformation of positive tree distances. Full pairwise matrices also identify their stationary frequency vector by row sums, so allowing the competing frequency vectors to be unknown does not remove this obstruction.

The arbitrary-topology proposal is answered negatively. A complete classification for more than five leaves remains open here. Passing all five-leaf tests is not asserted sufficient.

## Files

- `docs/paper.tex`, `docs/paper.pdf`: manuscript and claim-to-Lean map.
- `lean/GammaTopology/`: positive seven-edge path-sum definitions and proof drafts.
- `checks/verify.py`: independent exact checks of all 15 topologies, the two orbit classes, path sums, transformed four-point equations, normalization and probability marginals.
- `lean/palomar/GammaTopology/`: theorem-free canonical Challenge definitions, intentional Challenge holes, matching Solution, Comparator configuration and v0.4 metadata.
- `lean/scripts/`: statement/definition synchronization and axiom-audit commands.
- `RESEARCH.md`: selection, literature audit and deferred stronger classification.
- `VERIFICATION.md`: performed and unperformed checks.

## Verification status

The manuscript proof was independently reviewed by the coordinating agent. The Lean draft was reviewed against the mathematics and the relevant local Mathlib API declarations. **Lean elaboration/compilation and kernel verification were not run.** The proof library and Solution have no `sorry`, `admit` or added axioms; the Challenge intentionally contains theorem holes.

The analytic result is proved by convexity, not inferred from numerical testing. The exact checks verify the finite labeling and algebra independently. The Palomar package is prepared for submission review; no external submission, Comparator execution, NanoDa verification or acceptance is claimed.

The complete draft submission archive and reproduction instructions are in [SUBMISSION.md](SUBMISSION.md).

## Run checks

```bash
python3 checks/verify.py
python3 lean/scripts/sync_challenge.py --check
```

Optional future Lean checks, from `lean/`:

```bash
lake build
lake env lean scripts/Audit.lean
```

Toolchain: Lean `v4.37.0-rc1`; Mathlib pinned by the copied reference manifest at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

## Formal scope

A `Quintet` has seven arbitrary positive real edge lengths. `Quintet.dist` lists the exact ten path sums; `permB` and `permC` specify the alternative topologies. `no_pairwise_pair` rules out equality of even one positive off-diagonal state-pair entry across all leaf pairs. The explicit Gamma factors use `exp(-k * log t)` and the half-unit pendant normalization. Both shape orders are handled by verified-source relabeling identities.

The hereditary Lean target is for arbitrary ambient distance data containing the explicit normalized quintet restrictions. Ordinary graph restriction, suppression of degree-two vertices and adding extra leaves are background applications, not an unprovided graph formalization. The stochastic derivation of Steel's published pairwise formula and his positive NNI/clocklike constructions are credited background. Every new numbered scalar or ambient-data result has the corresponding formal target stated in the paper and metadata.

Prepared with OpenAI Codex / GPT-6 Astra Pro. Human peer review and publication-priority confirmation remain outstanding.
