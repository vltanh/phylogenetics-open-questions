# Proof map

[Manuscript](paper.pdf) · [Source](paper.tex) · [Statement inventory](../lean/scripts/targets.json) · [Proof dependencies](../lean/scripts/routes.json) · [Verification](../VERIFICATION.md)

The namespace is `CoopMinimumFaces`. [Main.lean](../lean/CoopMinimumFaces/Main.lean) states the comparison results in its `Proof` namespace. [Solution](../lean/palomar/CoopMinimumFaces/Solution.lean) exposes them at the names in [Comparator](../lean/palomar/CoopMinimumFaces/comparator.json). [Challenge](../lean/palomar/CoopMinimumFaces/Challenge.lean) imports the definition layer in [AreaDefs](../lean/CoopMinimumFaces/AreaDefs.lean), [SearchDefs](../lean/CoopMinimumFaces/SearchDefs.lean) and [Defs](../lean/CoopMinimumFaces/Defs.lean). The [independent statement check](../lean/scripts/Check.lean) applies the Solution to the supplied research statements.

## Rotation systems

An indexed edge has endpoints and a rational weight. Its outgoing darts are its even and odd codes. Vertex rows give the rotations, and `faceOrbit` follows reversal by rotation. Connectivity, the sphere equation and an ordered sublist on a single face are part of `diskEmbedded`. A marked corner can belong to a vertex of arbitrary degree. `isCOOP` requires the marked vertices to be exactly the leaves and their number to be at least three. The table is read only at indices in the ordered list.

| Manuscript | Lean results and argument |
| --- | --- |
| `lem:degree` | `normalized_size_bounds` in [Distance](../lean/CoopMinimumFaces/Distance.lean) sums dart incidences and substitutes the rank identity. |
| `thm:cert` | `distance_certificate` and `certificate_exact` in [Main](../lean/CoopMinimumFaces/Main.lean) use [Distance](../lean/CoopMinimumFaces/Distance.lean). The reachable minimum is obtained by clearing denominators. The stronger equivalence dispenses with connectivity and vertex membership. |
| `lem:representation` | [Decode](../lean/CoopMinimumFaces/Decode.lean) gives finite permutations with room for fresh darts. [Encode](../lean/CoopMinimumFaces/Encode.lean) and [Coding](../lean/CoopMinimumFaces/Coding.lean) relate cyclic rows, order, lengths and counts. [Journey](../lean/CoopMinimumFaces/Journey.lean) relates weighted walks. |
| `lem:normal` | [Minimum](../lean/CoopMinimumFaces/Minimum.lean) rules out unused nonbridges. [Surgery](../lean/CoopMinimumFaces/Surgery.lean) preserves connectivity and the chosen corners. [Suppress](../lean/CoopMinimumFaces/Suppress.lean) transfers potentials across suppression and compiles a simple normalized map. |
| `lem:reuse` | [Reuse](../lean/CoopMinimumFaces/Reuse.lean) charges each new traversal and the last vertex. [Routes](../lean/CoopMinimumFaces/Routes.lean) completes the connected union and bounds the total. |
| `thm:size` | `compressed_network` and `small_realization` give the rank and size bounds on a normalized realization of no greater rank. |
| `cor:edge` | `faces_lower_from_edges` takes a universal edge lower bound for disk realizations. It works without selecting a particular method for computing that bound. |

The permutation library uses active darts, rotation and reversal, with inactive fixed points available for insertions. [Third-party notices](../lean/THIRD_PARTY.md) identify the map and orbit library. The geometric interpretation of a connected rotation system of Euler characteristic two as a sphere drawing is used in the paper.

## Disk duality

| Manuscript | Lean results and argument |
| --- | --- |
| `lem:nesting` | `cheapest_sides_are_nested` in [Main](../lean/CoopMinimumFaces/Main.lean) uses [Sides](../lean/CoopMinimumFaces/Sides.lean) for existence, nonnegative edgewise submodularity and uncrossing. |
| `lem:splice` | [Splice](../lean/CoopMinimumFaces/Splice.lean), [SplitMap](../lean/CoopMinimumFaces/SplitMap.lean) and [Mirror](../lean/CoopMinimumFaces/Mirror.lean) split the chosen face, track cycles and reverse orientation. |
| `lem:gradient` | [Opposite](../lean/CoopMinimumFaces/Opposite.lean) gives the marked parity formula. [GradientSpace](../lean/CoopMinimumFaces/GradientSpace.lean) proves completeness by a pinned coloring and hidden parity count. |
| `lem:interval` | [Interval](../lean/CoopMinimumFaces/Interval.lean) converts walk masks to cut gradients and uses [ExtractPath](../lean/CoopMinimumFaces/ExtractPath.lean) in reverse. [CutCoding](../lean/CoopMinimumFaces/CutCoding.lean) translates doubled dart charges and feasible sides. |
| `lem:leaves` | [Leaves](../lean/CoopMinimumFaces/Leaves.lean) inserts zero pendants at chosen corners and proves the rank and distance invariants. |
| `thm:dual` | `cut_from_network`, `network_from_cut` and `bounded_faces_iff_bounded_hidden` use [DiskDual](../lean/CoopMinimumFaces/DiskDual.lean). The forward conversion has exact hidden count. The inverse requires a well-formed table and may decrease rank in normalization. |

## Numerical shellings and capacities

In [SearchDefs](../lean/CoopMinimumFaces/SearchDefs.lean), `Filling.Plan` is inductive. Its constructors specify a base edge, a division at a boundary vertex, or exposure of a vertex. The last case has a larger ordered label set. The constructors carry the numerical comparisons needed when going back to the parent. The table is evaluated on increasing pairs with integer indices from zero through the last boundary position. `Filling.Safe` bounds pairs of separated, strictly nested packings. It quantifies over the packing lengths, without selecting a particular optimum.

| Manuscript | Lean results and argument |
| --- | --- |
| `lem:expose` | `peeling_preserves_distances` in [Packing](../lean/CoopMinimumFaces/Packing.lean) proves safety after replacing selected chords by spokes. `Pack.swap` exchanges nested packings and `Cap.transfer'` applies the reflected order. |
| `lem:bands` | `peeling_preserves_bands` uses [Painting](../lean/CoopMinimumFaces/Painting.lean) for the exclusive-or decomposition into child intervals, with equality of total discrepancies for each demand. |
| `thm:shell` | `shelling_routes` uses [Roads](../lean/CoopMinimumFaces/Roads.lean) and [Shelling](../lean/CoopMinimumFaces/Shelling.lean). A fixed family of walks works for every interval. `Uses` records traversed edges with multiplicity, permitting reversal and concatenation. |
| `lem:load` | `paths_give_capacity` uses [Capacity](../lean/CoopMinimumFaces/Capacity.lean). Reweighting preserves the embedded graph. Summing traversal counts over sorted endpoint keys identifies each cut cost with weighted color changes. |
| `thm:filling` | `network_from_shelling` takes a simple indexed disk graph, numerical shelling, safety and nonnegative weights on bounded gap pairs. It concludes existence of a normalized COOP network with those split distances and rank at most the hidden count. |

The shelling theorem does not require metric separation of labels. Walks can have repeated vertices. The paper's algorithm erases cycles to keep walk descriptions short.

## Area bounds

[AreaDefs](../lean/CoopMinimumFaces/AreaDefs.lean) uses a finite index set and a successor permutation. In `DiskData` the boundary operator on oriented faces agrees with the rim on antisymmetric edge functions. Integer labels change by at most one on triangle edges. `Fans` records shortest paths with their distance equalities, triangle inequalities and the intersection of the paths to opposite centers from alternating pairs of consecutive rim edges. The paper derives these data from planarity. `IsCycle` specifies each row in coordinates starting at the source. `UnitTable` uses the indicated local Kalmanson minors, diagonal, symmetry, rim entries and the three-step bound.

| Manuscript | Lean results and argument |
| --- | --- |
| `lem:area` | `flat_edge_bound` and `geodesic_sides` in [Area](../lean/CoopMinimumFaces/Area.lean) control determinants and strict preferences. `disk_area_with_boundary` sums over oriented faces with a correction bounded by the unused variation on each edge. The Lean correction bound is on every vertex pair. `disk_area` takes zero correction. |
| `lem:increase` | `area_difference` and `area_monotone` in [AreaMonotone](../lean/CoopMinimumFaces/AreaMonotone.lean) use cyclic permutations of the index sums. `area_comparison` in [AreaRatio](../lean/CoopMinimumFaces/AreaRatio.lean) includes the rim error for a rational distance factor, with integer scales. |
| `thm:support` | `support_lower_bound` in [AreaCycle](../lean/CoopMinimumFaces/AreaCycle.lean) compares the area of a dominated table with six times the number of triangles. Applying the filling identity and Euler's formula to the COOP optimum is a manuscript argument. |
| `thm:circle` | `cycle_formula` evaluates the cyclic sum. `isometric_disk_bound` takes the Euler count, an injective rim with no successor cycle of length one or two and cycle distance rows. It proves the parity-sensitive lower bound on the interior count. The matching asymptotic upper bound uses He's construction in the paper. |
| `thm:loss` | `contracting_disk_bound` gives the finite inequality at rational scales. `annular_transfer` proves the distance estimate between lifted attachment positions. The paper constructs the annulus, controls the paths by projection and derives the limit for fixed real factors. |

## Contour search

| Manuscript | Lean results and argument |
| --- | --- |
| `lem:across` | `cross_test` in [Profiles](../lean/CoopMinimumFaces/Profiles.lean) compares an arbitrary integer threshold with the cross maximum via an equivalent quantified test using the exterior envelopes. |
| `lem:profiles` | `outside_profile_bound` assigns a tag from a finite type of size \(2r+1\). `outside_transfer` proves the exterior Monge inequality and `internal_transfer` proves the nested-pair inequality for signed guard values. |

The geometric arguments justify the input hypotheses of the numerical theorems. They include extracting a triangulation from a network, proving the distance lower bounds by repelling paths and obtaining a shelling from a triangulated disk. These steps, the triangulation contraction and gluing arguments, positivity reduction, rational bit bounds, contour representation, state counts, search correctness and running times are proved in the manuscript outside Lean. The [executable searches](../checks/fillings.py) and [contour implementation](../checks/contours.py) are tested separately.

[The route table](paper_routes.tsv) records references in the numbered proofs. [The audit](../lean/scripts/Audit.lean) follows local dependencies through helper definitions to the next mapped result. The route comparison checks the resulting edges by manuscript label.
