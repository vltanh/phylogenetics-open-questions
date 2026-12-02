# Draft Lean and Palomar status

The project pins Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The Challenge and Solution give five unfinished proofs. Lean, Comparator and NanoDa compilation were deferred.

The graph definitions encode copy leaves, rooting at an edge, child species sets, the cost of Algorithm 1 and eligibility from all triple LCAs. Theorem 1 is stated directly on this representation. The proof still needs a finite tree path development, including the equality case and projection onto the minimal subtree of a triple.

Theorem 2 is split into the margin bound, the restricted and unrestricted finite-sample error bounds, and the existence of a positive-loss interval. The candidate representation is a family of labelled quartet topologies that separates the candidate species trees. Margins on one unordered four-species set are represented using an ordering of its four members. Summing scores over all orderings multiplies them all by the same factor, 24. The finite-sample theorems permit choices of a minimizing root that depend on the entire sample. Convergence in probability follows from the displayed bounds as in the paper.

The probability-space construction remains unfinished. `CouplingLaws` explicitly takes the elementary Yule moment, Poisson marking and event-free probability facts from the manuscript as inputs. `ExactGeneObservations` exposes the pointwise bounds and admitted-quartet conclusions that must be connected to the realized and pruned copy trees, including use of Zhang et al.'s Proposition 3. Those two bridges are pending along with the theorem proofs. No kernel or statement elaboration check is claimed.
