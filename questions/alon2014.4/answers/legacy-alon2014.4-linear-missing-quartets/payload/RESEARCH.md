# Scope, prior art, and proof alignment

## Selection and contribution

`alon2014.4` asks to extend the full-quartet triplewise compatibility theorem to missing quartets. The question is stated in Section 6, p. 1506 of [Alon–Snir–Yuster (2014)](https://math.haifa.ac.il/raphy/papers/sub-compat.pdf). The contribution is now a theorem for every number of taxa and every topology assignment satisfying the local free-witness condition: for each missing support H, the union of missing supports meeting H in at least two taxa omits a taxon. It strictly contains the earlier linear-hole class. It is not a fixed-order enumeration result: the five/six certificates support a general gluing proof. Recognition, unique reconstruction, explicit small rejection certificates, a sharp overlap threshold, and quadratic-size missing families strengthen the result in the authors' requested direction.

## Prior-art boundaries

- [Colonius–Schulze (1981)](https://uol.de/f/6/dept/psycho/ag/kogn/colonius/Tree_structures_for_proximity_data_complete.pdf), *Tree structures for proximity data*, supplies the classical complete-quartet characterization. The representation is also recalled in Theorem 1 of [Huber–Moulton–Semple–Wu (2018)](https://doi.org/10.1007/s11538-018-0450-2).
- [Shutters–Vakati–Fernández-Baca (2013)](https://doi.org/10.1186/1748-7188-8-11), Theorem 3, already proves the stronger five-taxon fact that every incompatible quartet family contains an incompatible subfamily of at most three. The five-taxon existence lemma is background, independently checked here; it is not claimed as new.
- The original Alon–Snir–Yuster paper already supplies dense, locally compatible negative examples. This package does not rebrand a density counterexample as a new broad theorem.
- Search queries covered missing quartets, nearly full quartet systems, linear missing-support hypergraphs, compatibility, and local quartet characterization. No source asserting this linear-hole completion theorem was located. This is a recorded screening result, not an assurance of priority.
- Six-taxon triple checks are not claimed to be logically weaker in general than checking every triple: a minimal incompatible family of at most three quartets has no taxon appearing once, and therefore uses at most six taxa.
- The repository's existing `lin2026-strong.3-quartet-test-soundness` development informed increasing-embedding and finite-profile proof patterns. This package is self-contained and does not import that project, prove its target, or present its prior result as new.

## Exact semantic model

`Cell n` is an increasing embedding of four positions into `Fin n`; each support is represented exactly once. Digits 0,1,2 encode the partner of the smallest taxon. `PartialSystem n` supplies an optional digit. `LinearHoles` is exactly pairwise intersection size at most one for distinct missing supports. `WitnessHoles` requires an explicit taxon outside the union of all holes meeting each selected hole in at least two taxa; it is exactly the paper's stronger class.

`TreeLike Q` means every five-restriction equals one of fifteen literal binary-tree tables. This is the standard characterization, not an assumption of the desired partial completion. `ThreeCompatible P` has actual full `TreeLike` witnesses for any three observed entries; repeated entries allow one- and two-entry tests. `LocalThree P` checks these conditions on every five- and six-taxon restriction. By the cited characterization, this represents the paper's compatibility statements. The graph/table equivalence is not asserted as a Lean axiom or silently proved.

The five/six row lists were independently compared with literal unrooted trees. `SixClassify` and `treeLike6_classification` establish the finite six-table bridge inside Lean. `SmallModels` proves the finite-profile statements translate into the arbitrary-system model. `Counterexample` exports actual `ThreeCompatible` and nonextension statements, not only finite row predicates.

## Paper-to-Lean mapping

| Paper result | Declaration(s) | Proof content |
|---|---|---|
| Theorem 1.1 | `witness_completion_iff_local_three`, `witness_completion_iff_three` | Free-witness clean charts, anchored-six completions, global patching and uniqueness |
| Corollary 1.2 | `linear_completion_iff_local_three`, `linear_completion_iff_three` | Earlier linear-hole special case |
| Lemma 2.1 | `local_five_exists`, `local_five_unique` | Complete and one-hole certificates; minimum profile distance two |
| Lemma 2.2 | `local_six_exists`, `certificate_sound` | All fifteen hole positions; rejection/branch/row induction |
| Lemma 2.3 | `local_six_anchor_exists` | Six anchor certificates and 3,150 pair-forcing implications |
| Lemma 3.1 | `holes_unique_in_scope` | Two four-sets in at most six taxa overlap in at least two |
| Lemma 3.2 | `five_patches_coherent` | Common union completion and uniqueness |
| Lemma 3.3 | `witness_chart_coherent` | Free chart agrees with any clean chart through a single-hole six-set |
| Proposition 4.1 | `clean_forced_fill_correct`, `forced_fill_correct`, `no_local_extension` | Every compatible table agrees with each forced fill; restriction preserves extension |
| Theorem 5.1 | `overlap_two_counterexample` | Actual local compatibility, global nonextension, exact two holes and overlap |
| Proposition 5.2 | `quadratic_linear_design` | Ground cardinality, family cardinality, four-element containment, linearity |
| Proposition 5.3 | `linear_implies_witness`, `witness_class_strict` | Strict inclusion and a nonlinear family with no common anchor |
| Section 1 anchor case | `common_anchor_implies_witness` | Common omitted taxon implies the local witness condition |

Algorithm extraction, output tree syntax, and O(n^5)/O(n^4) accounting are proved in prose and checked in the prototype, rather than claimed as a formal machine-cost theorem. This boundary is separate from the exact numbered formal claims.

## Certificate trust and review

An accepting leaf names a profile matching every observed position. A rejecting leaf names a local constraint for which no profile matches the current partial assignment. A branch covers all three values. `certificate_sound` proves this recursive checker sound by induction. Generated checks use `decide +kernel`, not native evaluation or an added axiom. The Python checker traverses the supplied certificates exactly.

An independent agent reviewed the patching argument, model transfer, generic certificate proof, and algorithm accounting and reported no mathematical or semantic blocker. Root independently generated unrooted graphs by edge subdivision and used shortest-path four-point quartet tests: the 15 and 105 literal profile sets match; full-minus-one triplewise-compatible tables are exactly tree restrictions; the counterexample has all 286 triples compatible and maximum score 12/13. Source inspection found and corrected equality-transport directions and public-definition visibility. All Lean source remains uncompiled; elaboration and dependency closure are pending.

## Strengthening beyond linear holes

The first package required at most one missing support on every six-set. That
route cannot handle nonlinear missing patterns directly. The successful
extension isolates a clean five-chart around each hole, then proves that its
value agrees with every other clean chart containing that hole. The union
of a free chart and another clean chart has only that one hole. Arbitrary
five-sets are completed by adding a free witness and using an anchored-six
completion. This is an additional gluing argument, not a presumed global tree.

The finite anchored-six step first completes all ten anchored entries. Each
remaining quartet is forced by two anchored entries, so any disagreement is
detected by a triple. All six anchor positions and all 3,150 forcing cases
are explicit. The resulting O(n⁵) algorithm also extracts a certificate when
the failed final five-set itself has several holes: it either rejects an
anchored six-set or compares two conflicting clean charts on a second six-set.
The receipt includes a concrete instance taking this second path.

The root agent independently checked the new coherence, anchored extension,
forced-fill and rejection arguments and their Lean sources. The authoring
agent reviewed the root's analysis. No mathematical blocker was found. A
pinned Mathlib source check corrected an explicit `insert_subset_insert`
argument. All sources remain uncompiled.

[Fischer–Pott (2025)](https://doi.org/10.1007/s11538-025-01457-7), Definition 3.2,
provides the ordinary fixing-taxon concept. It forces a missing value only
conditional on existence. Our two-hole counterexample has ordinary fixing
taxa but remains incompatible, distinguishing the added existence condition.
The full common-anchor case is also known through complete rooted triples.
Neither special case is claimed as a new independent result. Searches for
local witnesses, missing supports, quartet completion and fixing taxa did not
locate the present varying-witness statement; this remains a limited audit.

The ten-taxon example has holes 0123, 0124, 5678, 5679 and no common omitted
taxon. More strongly, holes 0123, 0124, 0356, 1457 on eight taxa have free
witnesses 7, 6, 4, 3 while their overlap graph is connected and spans all taxa.
These examples exceed criteria requiring each overlap component to omit a taxon.

## What remains open

The support condition is sufficient, not a characterization of every harmless
missing pattern. Classification outside the free-witness class, its possible
algorithmic recognition complexity, and practical scaling remain open. The
overlap-two counterexample still rules out a universal replacement of the
linear pairwise overlap bound one by two. The larger class permits Θ(n⁴)
holes, the maximum possible order; no exact extremal constant is claimed.
Historical priority and human expert review remain unestablished.
