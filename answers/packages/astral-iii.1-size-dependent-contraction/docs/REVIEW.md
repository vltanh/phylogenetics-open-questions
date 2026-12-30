# Review record

## Mathematical/source audit

The primary ASTRAL-III question and the quartet objective were checked against the papers. A separate agent independently derived the two protected-lineage constructions, enumerated all 18 Kingman root histories, counted full quartet scores, and confirmed that only four quartet calls differ. The main proof uses a conservative unconditional lower score bound of -15; it does not require a specialized law on failure of the protected cherries.

The final model explicitly requires contraction to be a kernel of the observed unrooted topology with auxiliary randomness independent of latent histories. This fixes a potential conditioning gap in a looser marginal-only formulation. Unequal marginals are shown unsafe; no sufficiency result is asserted for equal nontrivial marginals.

## Paper/Lean correspondence

The proof development derives the root histogram from literal genealogies and the pair-merger enumerator. It derives score differences from literal split intersections on all four-label sets. These tables are conclusions, never hypotheses. The final `finite_model_witness_zero/one` targets connect both to explicit independent long-cherry failures and an arbitrary nonnegative normalized law on the complement. `finite_positive_branches` supplies finite positive lengths and their exponential survival identities.

The standard MSC exponential waiting law and independence of populations are model background. The standard strong law turns strict expected score gaps into inconsistency; the Lean target `positive_gap_stable` supplies the final deterministic inequality. No continuous-time probability-space construction or general ASTRAL consistency theorem is claimed formalized. The latter is credited published background in the deterministic policy classification.

## Checks actually run

- Exact root-history enumeration and quartet-score checks for both constructions.
- All 24 subsets of the three physical internal edges of the protected gene topologies.
- Full finite-branch MSC distributions for both deterministic witnesses, each on all 945 rooted binary gene trees, using a separate rational pure-death spectral transition calculation.
- 22 independent Challenge/Solution statement headers and shared definition copies, plus proof-hole/import scan.
- The manuscript was regenerated from TeX, and all page images were rendered and inspected. The reproducible release archive agrees byte for byte with its checksummed source payload.

## Lean verification

The pinned build compiled the proof library and the Challenge and Solution modules. All 22 Solution target signatures agree with the archived PR. The axiom audit reported only `propext`, `Quot.sound`, and `Classical.choice` as dependencies across the targets. The shipped Comparator accepted all 22 targets in NanoDa and the default Lean kernel.
