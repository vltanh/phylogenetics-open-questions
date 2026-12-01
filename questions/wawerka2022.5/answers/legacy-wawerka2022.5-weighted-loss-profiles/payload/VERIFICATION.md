# Verification record

## Performed

`python3 checks/verify.py` compares the prototype against two independent representations:

- Each switching is contracted to a literal binary tree; actual species paths, gene LCAs, duplications, and loss events are recomputed without using the profile DP.
- Gene leaves are assigned to explicit root-to-leaf paths of the unfolded network. Prefix LCAs determine the scenario; Type I/II path counts and direct/bypass literals are recomputed independently.

The recorded run passed **584 instances, 1,432 switchings, 571 full literal-scenario instances, and 4,088 weight queries**. It includes **11 multi-vector frontiers**, missing species, repeated gene labels, shortcut-containing and normal tree-child networks, nested reticulation structures, zero weights, all species represented, and the height-parameterized tradeoff example. Every returned displayed tree is independently rescored. The conflict recursion stayed within `2^(r+1)-1` calls in every instance.

`python3 checks/check_sources.py` checks:

- Exact canonical definitions copied into the Challenge;
- Matching Challenge/Solution target signatures;
- Public module headers on all Lean files;
- No proof admissions or added axioms in proof libraries or Solution;
- All comparator targets present and mapped to paper results.

These static checks do not elaborate Lean code or establish semantic correctness of tactic scripts.

## Not performed

Lean compilation, kernel checking, runtime axiom inspection, Comparator, NanoDa, and external Palomar submission were not run. No human mathematical review or source-author endorsement is claimed. This status is intentional: the requested deliverable allows source-reviewed, uncompiled Lean drafts.

The formal scope is the finite tagged-host model and the numbered manuscript results. The graph transfer, implementation correctness, and operational runtime refinement are explicitly outside it.

## Recheck

```sh
python3 checks/verify.py
python3 checks/check_sources.py
python3 checks/run.py checks/example.json
```

When compilation is desired in a suitable environment:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/WeightedLoss/comparator.json
```

The pinned source environment is Lean `v4.37.0-rc1` and the matching pinned Mathlib manifest. The comparator permits only Lean's three standard axioms. Those commands are instructions for a future check, not a record of successful execution.
