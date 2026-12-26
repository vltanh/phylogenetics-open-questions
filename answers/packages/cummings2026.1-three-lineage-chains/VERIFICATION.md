# Verification record

## Mathematical scope

The result uses the independently routed network multispecies coalescent from [Cummings et al., Sections 2.2 and 3](https://arxiv.org/abs/2608.03544). The chain has two terminals and no other entrance or exit. The rooted forest retains the identity of each merged pair. Equal kernels give equal topological gene tree laws by conditioning on that forest and applying the same continuation above the chain.

The independent review checked the routing polynomials, kernel composition, ordinary-edge criterion, positive mimicry and cancellation, fixed half-inheritance image and inverse, and the open overlap of chain counts at every finite length. The four-lineage review checked the shape aggregation and its positive level-1 quintet witness. Reversing the cycles changes the event that taxon E is the middle leaf by `4705859/206158430208`. Each labeled quintet with E as its middle leaf changes by `4705859/618475290624` by symmetry of the difference in the four singleton entry condition. The direct labeled-forest oracles reproduce the event gap and the individual differences.

## Lean scope

Lean proves the finite rooted-history kernel results and arbitrary finite continuation identity, the open count overlap and its inverse certificate, and the exact arithmetic and finite rooted merger computation for the quintet event. The manuscript supplies the continuous-time coalescent interpretation and the network application. The Python code evaluates exact fractions and compares labeled genealogy outcomes independently of Lean.

## Checks

The pinned Lake build, project-wide standard-axiom audit, and source synchronization checks pass. Comparator accepts the scoped Solution in the Lean kernel, NanoDa, and Con-Ron in verified mode. Con-Ron uses the same Comparator target list with the `con-ron --verified --jobs=1` checker enabled. The v0.4 metadata and standalone archive have their own checksum and build checks.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_targets.py --check
PATH="$(dirname "$(elan which lean)"):$PATH" lake env lake comparator --config=palomar/TwoCycleChains/comparator.json
```

## Open questions

- Full stochastic image for arbitrary inheritance.
- Classification of arbitrary serial chains with four or five entering lineages.
- General quintet feature identifiability and reconstruction with 2-cycles.
