# Paper and Lean coverage

`PathAttachmentChallenge` imports `PathAttachment.StatementJoint`. The statement modules copy the model definitions and use only Mathlib and each other. The Solution imports `PathAttachment.Main`.

## Literal model objects

| Paper object | Lean object and interpretation |
|---|---|
| Finite positive source law in open backbone gaps | `Atom`, `Atom.Positive`, `Atom.point`, `Valid` for an actual edge index and two positive endpoint contributions. |
| Physical probability and position | `physicalAtom`, `physicalAtom_spec`, `atom_point_interior`, `atom_physical_distance` for both directions of the barycentric encoding. |
| Observed corrected distances | `profile`, `Route.distance` for a computed route law and `networkProfile` for a literal ranked DAG. |
| Canonical endpoint masses and slope inversion | `mass`, `rawSlope`, `decode`, `decodedStem`. |
| Positive-run decomposition | `RunSystem` for starts, lengths, bounds, separated intervals, nonnegative entries, and exact positive support. No minimum or identifiability conclusion is a field. |
| Matching primal and dual witnesses | `RunSystem.edges`, `RunSystem.marks`, `Covers`, `Separated`, `coverAtom`. |
| Actual directed mixing graph | `RankedStep` lists lower-index parents and lengths/probabilities. `dagArc` is its actual adjacency relation. `BinaryDegrees` computes in/out degrees from adjacency. |
| Independent-parent marginal route | `dagRoute` recursively expands the ranked graph into `Route.source`, `Route.pass`, and `Route.mix`. |
| Realizing network | `NetworkWitness` contains the actual ranked program, graph degrees, unique sink, strict distinct source positions, and the route-computed profile. `NetworkRealizes` is existence of this object. |
| Positive ladder | `ladderProgram` and `ladderArc` for explicit finite vertices and arcs, prefix-sum probabilities, strictly increasing length potentials. |
| Left-of-knot probability | `NetworkWitness.leftOf` sums the masses of sources whose gap index is less than the knot index. `quartet` is the same sum for an atom law. |
| Joint raw input | `JointValid` tests the decoded mean, boundary probabilities and gap inequalities. `JointRealizes` requires the distance and probability data from the same witness. |
| Occupied gaps and inverse | `occupied`, `gapLaw`, `gapLeft` and `gapRight` describe the constructive inverse and its support. |

## Representation

A strictly increasing function on the natural numbers extends the supplied finite knots. Observations through the final knot suffice. The distance minimum uses `RunSystem` as input. A linear scan of the canonical masses produces these intervals. Raw feasibility and the joint spectrum do not need a run decomposition.

A source may appear repeatedly in the recursive expansion of the graph. Its probabilities sum to its marginal. A path in the ranked graph visits each vertex at most once. The joint statements concern the law of this single routed lineage.

Lean proves routing, degree balance, the ladder, distance inversion, feasibility and optimality, joint recovery from left-of-knot probabilities, both reticulation spectra and error bounds. The manuscript gives the caterpillar interpretation of route distances and split events. The run extraction algorithm and statistical interpretation are outside the formal statements.

[Proof correspondence](docs/FORMALIZATION.md) lists the public theorem statements and their locations.
