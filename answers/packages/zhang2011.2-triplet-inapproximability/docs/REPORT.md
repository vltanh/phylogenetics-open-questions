# Verification scope

The source uses homomorphic species-tree restrictions for incomplete genes. The cost-preserving map uses the same binary species trees and the same label count as MinRTI. The published lower bound is for arbitrary unweighted triplet sets and follows from sufficiently large hyperedges in a dual Set Cover instance. Private padding handles smaller nonempty edges, and the heavy weights are polynomial on the reduction images. The label count is polynomial in the universe size of the cited gap family.

Lean uses the companion MDC tree, clade and lineage definitions. It verifies that recursive restriction suppresses empty branches, preserves validity and retains exactly the sampled labels. It identifies the unique two-leaf clade of a valid triplet, proves the zero-or-one cost using clade equality, and proves equality for every feasible host and sum over a triplet profile. The published gap and reductions are used as source mathematics. The executable compares complete finite trees against independently counted embedded LCA paths, checks an unsuppressed-path discrepancy, and tests the finite padding and reduction gadgets.

The archive contains the exact shared Lean and Python files on which the sparse-triplet package depends.
