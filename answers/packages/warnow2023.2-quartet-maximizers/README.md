# The maximum quartet support trees of a WERN network

The [manuscript](docs/paper.pdf) advances [warnow2023.2](../../../questions/warnow2023.2.json). It classifies the trees that attain maximum support against the distinct quartet set returned asymptotically by QTC under WERN 2023. A cycle of length \(\ell\ge6\) contributes \(\binom{\ell-1}{2}-1\) choices independently of the other vertex-disjoint cycles.

On a six-cycle, one permissible QFM execution produces a three-cherry maximizer that cannot be turned into the true unmarked network by adding an edge. The manuscript gives the published-rule input order, passes, rollback points and recursion. A polynomial-time selector instead uses quartet support to locate the bottom ports and place them at opposite ends of the ordered ordinary path. On the exact set, it recovers the genetic tree and marked unrooted network. Statistical consistency follows from Warnow, Evans and Nakhleh’s complete-support theorem. Frequency-weighted estimators and other fixed QFM implementations are outside the counterexample.

The [finite checker](checks/verify.py) exhausts all labelled binary trees on six through eight ports, checks 81 independent gluing choices for two six-cycles, and verifies every eligible move and rank comparison in the QFM trace. The trace uses the published \(s-v\) score and permits the earliest maximum improving prefix described in the source.

## Lean and Palomar source

The [standalone Lean project](lean) uses a pinned Lean and Mathlib revision. Its [Palomar files](lean/palomar/WernQuartets) give matching challenge and solution statements. The seven main proofs are unfinished. Definitions encode the cut-edge scaffold with each local port order, quartet projections, all fit profiles, and the move and rollback rules for the exact trace. The manuscript proves scaffold and port-order recovery, contact addition, initialization and gluing of the QFM output, and applies the published QTC limit. Lean compilation and Comparator verification are deferred.

## Credit

Tandy Warnow, Steven N. Evans and Luay Nakhleh raised the original consistency question. The-Anh Vu-Le directed the research. OpenAI Codex developed the structural argument, manuscript, exact checks and Lean draft. A second Codex agent found the explicit QFM trace. The manuscript attributes QTC and prior network reconstruction to their respective mathematical authors.
