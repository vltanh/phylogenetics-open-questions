# Certified clock likelihood search with completion-class bounds

**Result status: Claimed.** This package answers `hendy2003.3` with a branch-and-bound method for homogeneous-clock CFN and JC likelihood on any finite number of taxa. It returns a finite-positive model and a certified interval containing the finite-edge likelihood supremum, with any requested positive absolute or multiplicative tolerance.

The pinned Lean build, all 59 original target axiom audits and independent Comparator checks with both Lean and NanoDa kernels pass. A complete audit covers 445 declarations from ClockSearch, CherryBounds and Solution; only the standard Lean dependencies occur.

## Result

An induced prefix topology represents every full topology that restricts to it. Its projected ordered-pattern likelihood dominates the full likelihood, so a recursive cherry bound can prune the entire completion class. Surviving full topologies are covered by finitely many ranked-height charts. Exponentials of height **increments** give polynomial likelihoods on compact cubes, including zero-length and infinite-height limits without a branch-length cap.

Exact rational interval bounds, midpoint incumbents and an explicit Lipschitz modulus force finite termination. For an absolute tolerance ε, the result satisfies `B ≤ L* ≤ U ≤ B + ε`. With `--relative-epsilon ρ`, it satisfies `0 < B ≤ L* ≤ U ≤ (1 + ρ) B`. The returned model has strictly positive finite lengths on every actual edge.

This is an objective-value certificate. It does not certify an exact maximizing topology, exact optimizer attainment, or a worst-case runtime improvement.

## Files

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Theorem map](docs/theorem_map.md), [literal targets](docs/targets.json), [verification record](docs/verification.md).
- [Literature and reuse](docs/literature.md), [question selection](docs/selection.md), [submission instructions](docs/submission.md).
- [Rational search CLI](checks/clock_search.py), [independent checks](checks/verify.py), [recorded results](checks/check_results.json).
- [Lean proof library](lean/ClockSearch), standalone reused [cherry-bound library](lean/CherryBounds), and [Palomar files](lean/palomar/ClockSearch).

## Run

From this directory, with Python 3:

```sh
python3 checks/clock_search.py checks/example.json --relative-epsilon 1/20
python3 checks/clock_search.py checks/boundary.json --epsilon 1/64
python3 checks/verify.py
python3 checks/source_audit.py
```

The first example removes **70 of 105 full five-taxon topologies** by pruning two three-taxon prefixes. It returns `U/B < 1.029`, satisfying the requested factor `1.05`. The boundary example performs parameter subdivision and returns a finite-positive JC model within `1/64` of the zero-length supremum.

`--budget K` is optional. If the budget interrupts the search before the requested inequality is certified, the output is explicitly **Partial** and retains a valid current interval. Without a budget, finite termination follows from the explicit dyadic depth proof. In relative mode, `depth_bound_tolerance = ρ B₀` is a sufficient tolerance for that proof; the final gap is bounded by `ρ B`, not necessarily by `ρ B₀`.

Input lists integer-labelled states, nonnegative integer counts, and model `CFN` or `JC`. A supplied seed is accepted only if its topology and ranking are valid and every actual edge has fidelity strictly between zero and one. Such a seed may have unit increments between tied incomparable vertex heights.

## Formal scope and provenance

There are **59 exact statement targets**, covering the actual Markov pruning likelihood, compact clock coordinates, projection, interval bounds, finite dyadic optimization, explicit depth/state bounds, and absolute/relative certificate implications. The Challenge imports only Mathlib; its shared definitions and target headers are checked against the proof sources. Only Challenge contains intentional proof holes. All 80 ClockSearch and 55 CherryBounds original theorem/lemma headers, both definition files and the 59-target manifest are preserved. See `checks/statement-fidelity.json` and `checks/verification.json` for the recorded comparison and checks.

The graph insertion/ranking enumerators and imperative queue are not extracted from Lean. Their coverage and invariant proofs are in the paper, with independent finite tests. The generic main Lean theorem takes a finite chart family explicitly; valid clock ranks supply the graph interpretation and positive lengths on all actual edges.

The package credits Hendy–Holland's cherry method and Sainudiin–Yoshida's established interval likelihood work. `CherryBounds` and `cherry_bound.py` reuse the `hendy2003.4` draft (PR 231). Equal-input pruning definitions and basic bounds adapt the `dinh2016.1` draft (PR 219). All required sources are included; sibling directories are not runtime dependencies.

Rebuild the deterministic `submission.zip` and integrity manifests with `python3 checks/package.py`. Reproduce the complete dependency audit with `lake env lean scripts/FullAudit.lean` from `lean/`.
