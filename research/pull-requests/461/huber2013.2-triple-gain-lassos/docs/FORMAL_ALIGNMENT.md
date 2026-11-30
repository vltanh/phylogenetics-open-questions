# Exact formal alignment

Status: draft Lean source, source reviewed, **not compiled**. Date: 29 November 2026.
The paper is the authoritative statement of the mathematical scope. Its Section 7
states precisely the boundary below.

| Paper result | Lean source | Formal meaning |
| --- | --- | --- |
| Forest-certificate kernel theorem, part 1 | `Main.kernel_propagates`, `kernel_iff` | Every actual selected parent observation propagates a homogeneous solution; all remaining rows reduce to residuals. |
| Same theorem, part 2 | `injective_iff_anchored` | Complete equivalence: injective exactly when each certified component has a nonzero residual. An explicit ambiguity vector proves necessity. |
| Same theorem, part 3 | `equal_observations_iff` | Entire unrestricted affine solution space over real heights, with free root parameters. Feasibility inequalities are not part of this statement. |
| General triangle/bridge basis | `TreeRows.baseEval_injective` | All real coefficients except 0 and −1, including ordinary triples (2) and padded increments (1). |
| Actual five-leaf binary shapes | `LiteralTrees.base_binary`, `alternate_binary`, `distinguishing_cluster`, `base_cuts_match`, `alternate_cuts_match` | Finite laminar hierarchies with all singleton clusters and exactly two maximal proper children per interior cluster; their actual cut lists agree with their non-root clusters. |
| Proper equidistant witnesses | `base_positive`, `alternate_positive`, `base_equidistant`, `alternate_equidistant` | Every displayed cut has positive length; every singleton root-path sum equals the root height. |
| Actual triple counterexample | `literal_base_injective`, `literal_counterexample` | Fixed-shape injectivity of the actual edge-cut observations, and equal observations from distinct positive binary hierarchies. |
| Literal cut-sum padding lemma | `anchor_padding`, `selected_card`, `padded_card` | Arbitrary disjoint-label edge lists; both selected sides nonempty; exact cut-sum identity and observed-set cardinality. |
| Arbitrary-anchor witness equality | `padded_counterexample`, `calibration_counterexample` | All four padded observations and all calibration sets with base labels contained in `{0}` agree. |
| Explicitly calibrated injectivity | `padded_calibrated_injective` | The literal extended cut maps are injective provided the supplied calibration map is injective. That background hypothesis is visible. |

## What is not hidden in the formal statements

The `Forest` structure has a parent/depth witness for actual observations. It
does not contain kernel dimension, propagation, rank, or injectivity as a field.
The source proves those consequences. The general coefficients are nonzero;
this is needed when traversing an observation in reverse.

The full-data calibration theorem is not a Lean axiom. It is the named `hcal`
argument to the calibrated-injectivity theorem. Its mathematical source is
Pachter–Speyer (2004), applied through a positive-weight perturbation and the
unique equidistant center. A rank basis of the calibration matrix is chosen in
the paper; its existence and minimum cardinality are not a new formal theorem.

All kernel/fiber dimension statements concern unrestricted real height vectors.
The single-anchor corollary is a pattern-level lasso criterion and linear-kernel
classification. A particular feasible fiber may have lower dimension on a
zero-pendant boundary. Strict positivity of every edge at a feasible point gives
the same local feasible dimension. The paper-level boundary example is checked
by `checks/check_boundary.py`; no new formal feasible-dimension theorem is claimed.

## Paper-level bridges outside the Lean target

The source does not formalize a universal graph-theoretic rooted-tree library.
It does not prove that every finite graph admits a spanning forest, the general
LCA/height reduction, the open height-cone perturbation, the frame-matroid basis
classification, greedy optimality/complexity, the single-anchor classification,
or the full-data reconstruction theorem. The paper proves or cites them with
their actual hypotheses. The finite-tree witnesses and arbitrary-anchor
cut transport are proved directly, so they are more than checked value vectors.

## Target synchronization

The Challenge embeds `Defs.lean` byte for byte and imports only Mathlib. The
Solution imports the library, declares exactly the same eight theorem signatures
under `TripleGainChallenge`, and proves them by the corresponding declarations.
`lean/scripts/sync_challenge_defs.py --check` verifies the definition copy;
`checks/check_package.py` checks signatures, source holes, names, metadata and
archive contents. These checks do not elaborate Lean and do not certify a kernel
proof. Future compilation and Comparator commands are documented separately.
