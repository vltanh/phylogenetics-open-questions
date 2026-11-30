# Serial 2-cycles: exact compression and a sharp quintet boundary

**Question:** [`cummings2026.1`](https://arxiv.org/abs/2608.03544), Section 5: what quintet concordance factors identify about 2-cycles, including arbitrary chains.

**Result: Partial.** An arbitrary chain carrying at most three sampled gene lineages has exactly two multiplicative rooted-forest coordinates. We give the complete positive stochastic image and inverse for one half-inheritance cycle, and show that arbitrarily large cycle counts coincide with one cycle on nonempty open parameter sets. A positive quintet counterexample proves that the three-lineage bound is sharp.

[Paper PDF](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof map](PROOF_MAP.md) · [Research record](RESEARCH.md) · [Verification](VERIFICATION.md)

## Main results

- For a cycle with inheritance `g`, `h=1−g`, and parental-edge survival probabilities `x,y`, the coordinates are `a=g²x+h²y+2gh` and `b=g³x³+h³y³+3g²hx+3gh²y`. The complete seven-state rooted-history kernel satisfies `K(a,b)K(c,d)=K(ac,bd)`.
- A chain therefore depends only on `A=∏a` and `B=∏b`, regardless of order. Equal kernels preserve full topological gene distributions in arbitrary surrounding networks whenever at most three lineages enter; there is no bound on the total taxon count.
- A chain is equivalent to one ordinary edge exactly when `B=A³`. Strictly positive mimic families and cancellation between two individually non-tree-like cycles are explicit, including positive connecting edges.
- For inheritance `1/2`, set `S=4A−2` and `D=32B−S³−12S`. The exact positive stochastic image is `0<S<2`, `0≤D<3S³`, and `D<3S(2−S)²`. The inverse is `x,y=(S±sqrt(D/(3S)))/2`, uniquely up to exchanging parents.
- For every `n≥2`, a nonempty open region in all `4n−1` positive parameters of `n` cycles and their spacers has a one-cycle representative. Exact cycle-count ambiguity therefore persists on open sets for arbitrarily large counts, beyond isolated exceptional examples.
- With four entering lineages, order matters. Reversing two positive cycles in an explicit positive five-taxon network changes a quintet event probability by exactly `4705859/206158430208`.

This does not classify arbitrary four- or five-lineage chains, identify all numerical parameters, characterize the full stochastic image for arbitrary inheritance, or solve the full original question. The equivalences concern topological gene trees; metric and sequence laws need not agree.

## Exact calculator and checks

The calculator accepts a JSON list of cycle records `{"g":"1/2","x":"9/10","y":"7/10"}` and ordinary edges `{"edge":"99/100"}`, in backward-time order. It returns exact rational coordinates, the seven-state kernel, the edge-equivalence test, and the half-inheritance compression certificate when available.

```sh
python3 checks/compress.py checks/example.json
python3 checks/verify.py
python3 checks/independent_audit.py
python3 lean/scripts/sync_targets.py --check
```

The genealogy checks independently enumerate parental choices, merger histories, and actual unrooted quintet topologies. The second oracle derives its own pure-death probabilities and tests the quintet event after literal graph root suppression.

## Lean and Palomar

[Definitions](lean/TwoCycleChains/Defs.lean), [composition and mimicry](lean/TwoCycleChains/Main.lean), [stochastic image](lean/TwoCycleChains/Image.lean), and [sharp boundary](lean/TwoCycleChains/Boundary.lean), and [arbitrary cycle counts](lean/TwoCycleChains/ArbitraryCount.lean) contain complete proof source drafts. [Challenge](lean/palomar/TwoCycleChains/Challenge.lean) imports only Mathlib and copies the definitions literally; [Solution](lean/palomar/TwoCycleChains/Solution.lean) repeats every target signature literally. The target list and sync script generate both interfaces and the Comparator configuration.

**Source-reviewed and uncompiled.** No Lean elaboration, kernel verification, executed axiom audit, Comparator/NanoDa success, human endorsement, or external Palomar submission is claimed. Only the independent Challenge has intentional admissions. Continuous-time NMSC semantics and the graph application are explained in the paper; the Lean model proves the concrete finite routing and continuation identities, including an executable finite rooted-gene completion that derives the quintet observation weights.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Use `lean/formalization.yaml` and the submission coordinates prepared in `PALOMAR_SUBMISSION.md`. Lean and Mathlib are pinned. This directory follows the requested Fischer reference layout and is licensed Apache-2.0 under the repository license.
