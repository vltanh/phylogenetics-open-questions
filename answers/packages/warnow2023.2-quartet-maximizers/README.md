# The maximum quartet support trees of a WERN network

The [manuscript](docs/paper.pdf) advances [warnow2023.2](../../../questions/warnow2023.2.json). It classifies the trees that attain maximum support against the distinct quartet set returned asymptotically by QTC under WERN 2023. A cycle of length \(\ell\ge6\) contributes \(\binom{\ell-1}{2}-1\) choices independently of the other vertex-disjoint cycles.

On a six-cycle, one permissible QFM execution produces a three-cherry maximizer that cannot be turned into the true unmarked network by adding an edge. The manuscript gives the published-rule input order, passes, rollback points and recursion. A polynomial-time selector instead uses quartet support to locate the bottom ports and place them at opposite ends of the ordered ordinary path. On the exact set, it recovers the genetic tree and marked unrooted network. Statistical consistency follows from Warnow, Evans and Nakhleh’s complete-support theorem. Frequency-weighted estimators and other fixed QFM implementations are outside the counterexample.

The [finite checker](checks/verify.py) exhausts all labelled binary trees on six through eight ports, checks 81 independent gluing choices for two six-cycles, and verifies every eligible move and rank comparison in the QFM trace. The trace uses the published \(s-v\) score and permits the earliest maximum improving prefix described in the source.

## Completion by edge addition

For a cycle of length \(\ell\), the number of local maximizers admitting completion to the unmarked network is four at length six and three at every larger length. Multiplication over cycles gives the exact global count. Under uniform tie breaking the probability of admitting completion is at most \((4/9)^k\) for \(k\) cycles.

## Verification

Run `python3 checks/verify.py` to check the finite cases. The rotation check compares each cyclic deletion with the allowed quartet set and tests the central exception on the six-cycle.

Run `lake build WernQuartets Palomar` in [lean](lean). The [proofs](lean/WernQuartets/Main.lean) derive local quartet support, the unique opposite gap placement on an ordered scaffold, the exclusion of interior cuts apart from the exceptional case, and the obstruction for an interior bottom cherry. The classification of local and global maximizers, the optimality and probability statements on six ports and the QFM pass witness have unfinished Lean proofs. The manuscript gives the graph reconstruction, counting and statistical arguments.
