# Nonexpansive neighbor-joining reductions and a sharp obstruction to averaging

On one positive nine-taxon input, the unique NJ join increases the distance to the nearest additive metric for every interior convex weight. The increase is exact for an unshifted merged row. Endpoint reductions are universally nonexpansive. The decoder keeps global NJ selection and uses a quartet lower bound and a feasible tree to certify an averaging weight. If the check fails, retaining one representative keeps the nonexpansiveness guarantee.

- [Paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and primary literature audit](SOURCE_AUDIT.md)
- [Lean proofs](lean/SafeAgglomeration/Main.lean)
- [Standalone Palomar archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Run `python3 -B checks/verify.py` for exact synthetic tests. To use the decoder, pipe a JSON object to `python3 checks/solve.py`. Include `labels`, a list of strings, and `distances`, a list of triples `[label_a, label_b, "rational distance"]`. Optional `reference_edges` uses triples `[vertex_a, vertex_b, "nonnegative rational length"]` to specify a feasible unrooted reference tree whose labelled leaves are the inputs. Without it, the program builds an NJ reference and clips negative branches to zero. The optional `target_weight` defaults to one half. The decoder scans up to `quartet_budget` quartets per step, with a default of 256 and JSON null for exhaustive scans. Output includes the topology's nontrivial splits and each step's weight, lower bound, reference upper bound and certifying interval. A null interval indicates a representative restriction, which is safe without a certificate.

Lean verifies the quartet lower bound, the exact initial and reduced radii, the strict join minimum, endpoint restrictions and the reference-based certificate. It proves protected-split error propagation given the projected reference. The manuscript supplies that tree construction and the iterative recovery proof.
