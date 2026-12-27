# Five-taxon obstructions to Gamma pairwise mimicry

**Question:** `steel2009.2` (Steel, 2009, Section 4). Can the alternative tree in the Gamma pairwise nonidentifiability theorem have any prescribed different topology?

**Result:** No. Positive five-taxon trees with cherries `ab,de` and middle leaf `c` cannot have matching pairwise equal-input Gamma distributions with either `(ac,d,be)` or `(ad,c,be)`, for any distinct positive Gamma shapes and any positive branch lengths. These are the two simultaneous-relabeling classes with no shared cherry. Every larger pair containing either restriction is also excluded.

The proof establishes a stronger scalar fact for every strictly increasing, strictly convex transformation of positive tree distances. Full pairwise matrices also identify their stationary frequency vector by row sums, so allowing the competing frequency vectors to be unknown does not remove this obstruction.

The arbitrary-topology proposal is answered negatively. A complete classification for more than five leaves remains open here. Passing all five-leaf tests is not asserted sufficient.

## Files

- `docs/paper.tex`, `docs/paper.pdf`: manuscript and claim-to-Lean map.
- `lean/GammaTopology/`: positive seven-edge path-sum definitions and proofs.
- `checks/verify.py`: independent exact checks of all 15 topologies, the two orbit classes, path sums, transformed four-point equations, normalization and probability marginals.
- `lean/palomar/GammaTopology/`: theorem-free canonical Challenge definitions, intentional Challenge holes, matching Solution, Comparator configuration and v0.4 metadata.
- `lean/scripts/`: statement/definition synchronization and axiom-audit commands.
- `RESEARCH.md`: selection, literature audit and deferred stronger classification.
- `VERIFICATION.md`: performed and unperformed checks.

## Verification status

The pinned build and both axiom audits passed for all 17 Lean targets. The shipped Comparator accepted them in NanoDa and the default Lean kernel. The Challenge intentionally leaves the 17 target proofs open.

The proof uses convexity. The exact computations independently check the finite labeling and algebra. The source synchronizer also compares the fixed model definitions in Challenge with the library definitions.

The complete draft submission archive and reproduction instructions are in [SUBMISSION.md](SUBMISSION.md).

## Run checks

```bash
python3 checks/verify.py
python3 lean/scripts/sync_challenge.py --check
```

From `lean/`, reproduce the build, axiom audit and Comparator checks.

```bash
export LEAN_NUM_THREADS=1
export PATH="$(lean --print-prefix)/bin:$PATH"
lake build
lake env lean -j1 scripts/Audit.lean
lake comparator --config=palomar/GammaTopology/comparator.json
```

Toolchain: Lean `v4.37.0-rc1`; Mathlib pinned at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

## Formal scope

A `Quintet` has seven arbitrary positive real edge lengths. `Quintet.dist` lists the exact ten path sums; `permB` and `permC` specify the alternative topologies. `no_pairwise_pair` rules out equality of even one positive off-diagonal state-pair entry across all leaf pairs. The explicit Gamma factors use `exp(-k * log t)` and the half-unit pendant normalization. Both shape orders are handled by kernel-checked relabeling identities.

The hereditary Lean target is for arbitrary ambient distance data containing the explicit normalized quintet restrictions. Ordinary graph restriction, suppression of degree-two vertices and adding extra leaves are background applications, not an unprovided graph formalization. The stochastic derivation of Steel's published pairwise formula and his positive NNI/clocklike constructions are credited background. Every new numbered scalar or ambient-data result has the corresponding formal target stated in the paper and metadata.

Prepared with OpenAI Codex / GPT-6 Astra Pro. Human peer review and publication-priority confirmation remain outstanding.
