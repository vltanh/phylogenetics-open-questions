# Verification scope

The [proof map](FORMALIZATION.md) specifies the agreement between numbered paper results and comparison targets. The library and Solution share a proof structure under separate namespaces. The generated model module contains the definitions used by both comparison inputs. [Typed examples](../lean/scripts/Check.lean) elaborate the research statements using the Solution. The [audit](../lean/scripts/Audit.lean) walks declarations in every library module and the Solution with `Lean.collectAxioms`. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The joint history theorem uses literal switched trees, including free sinks. The common-length proof treats zero and positive diagonals separately. It charges an unselected prefix through its last inserted vertex. The global theorem applies to finite sets of histories, while the paper derives the finite encoding of the binary skeletons.

[Executable tests](../checks/verify.py) compare the mask transform with a dense minimization, the tree messages with literal state assignments and the parent-list enumeration with adjacency subsets. The subdivision tests include an incompatibility between separately optimal lengths at different sites, switch fees, charged inactive prefixes and cyclic costs forcing long chains.

[Local verification](../SUBMISSION.md) covers the paper dependencies, implementation examples, pinned Lake build and independent kernel checks. The older build records in `checks/integration-evidence/` concern the dated revision identified by `checks/build-repair-verification.json`.
