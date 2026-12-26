# Formal statements and assumptions

The [proof map](../README.md) pairs each comparison target with its proof and the corresponding part of the paper. The library uses independent column switchings, arbitrary orientations of nonconstant binary splits and finite groups of entries. The [comparison statements](../lean/palomar/SparseSplits/Challenge.lean) import definitions and use proof placeholders. [Solution](../lean/palomar/SparseSplits/Solution.lean) imports the proofs independently. The axiom audit checks the library and Solution.

## Graphs and fitting

Graph stores a finite arc set, injections for the leaves and hybrids, and a root. Validity requires the degree and acyclicity conditions, disjoint cycles with the length cutoff applied after excluding the root, and a witnessing cycle for each hybrid. Section 1 gives the degree identity and derives the gall witnesses from the source assumptions. Bound gives the finite search limit. Realize proves both directions of the switching and single-change equivalence and constructs a pendant split.

Model uses rooted representatives. An estimate of the semi-directed topology forgets internal names and root placement. The minimum over representatives has the same hybrid count as the minimum over topologies by the split description in Section 4. For any feature, the universal statement on an empty feasible set is vacuous. The executable flags infeasibility and omits the estimate in that case.

Repair, Local and Cover prove the distance characterization, the column and cell formulas and the correctness of pruning by set inclusion. Robust interpolates on whole groups, preserving the mask for the lower bound. Recovery combines the column formula with the radius theorem and the independent bounded sums in Witness. Its probability bound applies to the existence of an adverse perturbation. Coverage supplies feasibility under a clean truth. The bound allows independent nonidentically distributed columns and counts rooted representatives in the union bound.

## Sharp panel size

Ring encodes a marked order by a bijection on the initial segment of the natural numbers. Values outside this segment do not matter. The crossing graph formulation uses equality of labels along its edges. Cut propagates variation across crossing splits. Facts, Interior, Ends, Order and Sunlet prove the size and rigidity properties. Needed uses adjacent swaps and disjoint transition classes. Design treats repeated calls and permits trivial columns in the lower bound.

Main connects these arguments to the graph estimator. The upper bound assumes the profile disjunction of Separator. A compatible nontrivial split rules out the certificate, and a marked layout must satisfy its step cuts. The lower bound assumes candidate witnesses for the rival layouts. The contraction, rooting, switching and realization arguments in Sections 4 and 5 discharge these assumptions on paper. The executable and the use of Gusfield's reconstruction algorithm in Section 7 are outside the Lean proof.

## Reproduction

Run the [finite checks](../checks/verify.py) and the commands in the [README](../README.md). The graph check generates skeletons by Prüfer words, expands cycles, tests hybrid sources in the forest of ordinary edges and explicitly switches parents. For genuine presentations, every component of the forest has at most one hybrid. Conversely deleting both parent edges per hybrid leaves one more component than there are hybrids, so the source-free component can be rooted on an ordinary edge. Its vertices have no prescribed incoming edges. Orient the other components away from their hybrid sources and insert the prescribed incoming edges. A directed cycle would traverse a ring with a sink, which is impossible.

The repair check evaluates full products of candidate columns, including coupled group assignments. The adversarial example and the input with no observations test feasibility and ambiguity.
