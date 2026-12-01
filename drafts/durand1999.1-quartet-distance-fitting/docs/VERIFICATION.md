# Published answer, claimed quartet extension and verification

Review date: December 1, 2026. The general reliability guarantee has a
verified negative literature answer. The additional all-symmetric-norm
quartet results in this package remain our unpublished **Claimed** work.

## Primary-source basis for the literature answer

[Durand (1999)](https://doi.org/10.1090/dimacs/047/04), Section 3, p.74,
defines an Lp-distance fit of the distances measured within a multiple
alignment, explicitly distinguished from minimum pairwise alignments.
For non-additive input it asks whether minimizing Equation 3.1 yields a
good approximation to the true tree. It mentions noisy data, poor
alignments and a possibly non-tree generating process; there is no
assumption of correctly specified evolutionary-distance correction.
Original PDF SHA-256: `a1aaa376aa03f25ca2109b9346603ab73224b2f1586b229aad1747617fbc2b2a`.

[Susko, Inagaki and Roger (2004)](https://doi.org/10.1093/molbev/msh159),
Equation 9 and the Connections Between LS, ME and NJ section, directly
consider the same least-squares fitting objective, including constrained
nonnegative branch lengths. Point2 on p.1640 says constrained LS has
the same inconsistency zone as NJ under concave distance misspecification.
Their explicit nonempty zones yield an incorrect topology with probability
tending to one, despite increasing data. This is not merely an NJ result
or an artifact of permitting negative branches. The direct published
result negates a general reliability guarantee for Durand’s criterion.
It does not say every distance model or every input is unreliable.
The published PDF was read directly; SHA-256:
`0fcb0daf8bf56248883291f415ce9a2c43fb551c22f0ceef625b5e97a2b56c18`.

That literature answer is independent of the new package’s proofs and
is credited as established work. The package does not claim to originate
least-squares inconsistency or to formalize the entire 2004 paper.

## Separate claimed extension and original model

The extension computes a common nearest quartet tree for every norm
invariant under coordinate permutations and individual sign changes.
It proves the residual value, strict optimal split and sharp norm-dependent
recovery radius, then gives explicit binary-model pairing inequalities
and an exact finite mismatch example. The standard four-point tree
condition is credited to Buneman. The already-known wrong-topology
phenomenon is background; the common norm formulation and sharp quartet
calculation are claimed here. Searches of symmetric-norm quartet
projections, recovery radii, nearest tree metrics and related least-squares
work found no earlier exact all-norm statement. This is bounded screening,
not proof of originality.

The formal `Data` has one coordinate per unordered pair, in the order
ab,cd,ac,bd,ad,bc. The source’s symmetric-matrix sum may duplicate
coordinates; that changes norm scaling but not its minimizers. The
reported radius explicitly uses this six-coordinate convention. A
`Gauge` records the norm properties and signed-permutation invariance
as visible assumptions; no desired projection/radius conclusion is
assumed. `MetricInput` is the four triangle systems, and `fit_realizes`
constructs nonnegative pendant and internal lengths. Lower bounds hold
for all vectors satisfying the explicit four-point alternatives, hence
for actual quartet tree metrics. Only quartets and unweighted symmetric
norms are covered; arbitrary taxa and weighted least squares are not
claimed by the extension.

All 15 original public/private theorem/lemma signatures, all mathematical
definitions, Challenge, Solution wrappers and Comparator configuration
are preserved. Proof repairs only unfold vector head/tail projections,
unfold local relabelings in contrast bounds and propagate the already
displayed equality before nonlinear arithmetic. The manuscript’s
rotation, contrast and four-point proof routes are retained.

| Manuscript | Original configured targets |
|---|---|
| Theorem 1: contrasts and projection | basic_contrast, width_pos, cross_contrasts, fit_realizes, fit_score, proj_bound, strict_split |
| Theorem 2: sharp radius | recovers, radius_witness |
| Theorem 3: mismatch region and empirical transfer | mismatch_region, empirical_margin, convergent_pairings |
| Example and additive correction | corrected_path, finite_example |

## Explicit formal boundary

Raw binary-model mismatch entries are concrete formal definitions. The
probabilistic edge-flip process and the derivation of products along its
paths are justified in the manuscript and independently enumerated in
Python, rather than constructed in Lean. The strong law and Hoeffding
inequality are published probabilistic inputs to the manuscript. The
formal convergence target accepts three explicit convergence hypotheses;
it does not prove a strong law or assume the desired topology.
The empirical margin and correction algebra are proved.

Thus all 14 configured deterministic targets are verified. The statistical
application has a paper-level probability argument with these stated
inputs, not a hidden formal probability axiom. Constructing concrete Lp
instances, relabelling the chamber to all orders, and interpreting path
vectors as leaf-labelled graphs are standard paper correspondences;
this package’s formal model is the stated six-coordinate quartet model.

## Executed checks

Pins: Lean 4.37.0-rc1 and Mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The full build and all
14 exact-target axiom checks pass. Comparator accepts the unchanged
Challenge types using NanoDa and Lean default kernels. The existing
enforcing `import all` audit checks 91 library/Solution declarations
including private and generated helpers; only `propext`,
`Classical.choice` and `Quot.sound` occur. The 14 intentional Challenge
holes are excluded. `checks/kernel-verification.json` records actual
build/kernel log hashes; `checks/proof-routes.tsv` preserves the
audit’s dependency routes, which follow the manuscript’s argument. A
dash marks an empty field in the packaged TSV.

The independent exact checker reconstructs nonnegative branch lengths
for 1,756 integer metrics in an ordered chamber and compares 41,715 rival
fits using six Ky Fan norms. Its root/edge-flip enumeration gives a
strictly positive binary process and an exact 4,096-site alignment with
pairing sums `(104,98,110)/128`; the wrong split is strict. Finite grid
checks are implementation evidence, not a proof over all metrics/norms.
The unbounded deterministic result is the formal proof.

Static checks validate shared definitions, all 14 target signatures,
proof-admission exclusion, original pins and official v0.4 metadata
schema. The deterministic archive check compares all source/artifact
bytes and their SHA-256/CRC values. The imported question map attaches
`durand1999.1` only to #544. Raw/canonical packages are provenance copies
of one contribution. No external registry acceptance or human peer
review is represented.
