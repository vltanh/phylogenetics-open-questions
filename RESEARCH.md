# Scope, prior art, and proof alignment

## Selection and contribution

`alon2014.4` asks to extend the full-quartet triplewise compatibility theorem to missing quartets. The question is stated in Section 6, p. 1506 of [Alon–Snir–Yuster (2014)](https://math.haifa.ac.il/raphy/papers/sub-compat.pdf). The contribution is a theorem for every number of taxa and every topology assignment with a linear family of missing supports. It is not a fixed-order enumeration result: the five/six certificates support a general gluing proof. Recognition, unique reconstruction, explicit small rejection certificates, a sharp overlap threshold, and quadratic-size missing families strengthen the result in the authors' requested direction.

## Prior-art boundaries

- [Colonius–Schulze (1981)](https://uol.de/f/6/dept/psycho/ag/kogn/colonius/Tree_structures_for_proximity_data_complete.pdf), *Tree structures for proximity data*, supplies the classical complete-quartet characterization. The representation is also recalled in Theorem 1 of [Huber–Moulton–Semple–Wu (2018)](https://doi.org/10.1007/s11538-018-0450-2).
- [Shutters–Vakati–Fernández-Baca (2013)](https://doi.org/10.1186/1748-7188-8-11), Theorem 3, already proves the stronger five-taxon fact that every incompatible quartet family contains an incompatible subfamily of at most three. The five-taxon existence lemma is background, independently checked here; it is not claimed as new.
- The original Alon–Snir–Yuster paper already supplies dense, locally compatible negative examples. This package does not rebrand a density counterexample as a new broad theorem.
- Search queries covered missing quartets, nearly full quartet systems, linear missing-support hypergraphs, compatibility, and local quartet characterization. No source asserting this linear-hole completion theorem was located. This is a recorded screening result, not an assurance of priority.
- Six-taxon triple checks are not claimed to be logically weaker in general than checking every triple: a minimal incompatible family of at most three quartets has no taxon appearing once, and therefore uses at most six taxa.
- The repository's existing `lin2026-strong.3-quartet-test-soundness` development informed increasing-embedding and finite-profile proof patterns. This package is self-contained and does not import that project, prove its target, or present its prior result as new.

## Exact semantic model

`Cell n` is an increasing embedding of four positions into `Fin n`; each support is represented exactly once. Digits 0,1,2 encode the partner of the smallest taxon. `PartialSystem n` supplies an optional digit. `LinearHoles` is exactly pairwise intersection size at most one for distinct missing supports.

`TreeLike Q` means every five-restriction equals one of fifteen literal binary-tree tables. This is the standard characterization, not an assumption of the desired partial completion. `ThreeCompatible P` has actual full `TreeLike` witnesses for any three observed entries; repeated entries allow one- and two-entry tests. `LocalThree P` checks these conditions on every five- and six-taxon restriction. By the cited characterization, this represents the paper's compatibility statements. The graph/table equivalence is not asserted as a Lean axiom or silently proved.

The five/six row lists were independently compared with literal unrooted trees. `SixClassify` and `treeLike6_classification` establish the finite six-table bridge inside Lean. `SmallModels` proves the finite-profile statements translate into the arbitrary-system model. `Counterexample` exports actual `ThreeCompatible` and nonextension statements, not only finite row predicates.

## Paper-to-Lean mapping

| Paper result | Declaration(s) | Proof content |
|---|---|---|
| Theorem 1.1 | `linear_completion_iff_local_three`, `linear_completion_iff_three` | Unique five-completions, six-taxon coherence, global patching, necessity |
| Lemma 2.1 | `local_five_exists`, `local_five_unique` | Complete and one-hole certificates; minimum profile distance two |
| Lemma 2.2 | `local_six_exists`, `certificate_sound` | All fifteen hole positions; rejection/branch/row induction |
| Lemma 3.1 | `holes_unique_in_scope` | Two four-sets in at most six taxa overlap in at least two |
| Lemma 3.2 | `five_patches_coherent` | Common union completion and uniqueness |
| Proposition 4.1 | `forced_fill_correct`, `no_local_extension` | Every compatible table agrees with each forced fill; restriction preserves extension |
| Theorem 5.1 | `overlap_two_counterexample` | Actual local compatibility, global nonextension, exact two holes and overlap |
| Proposition 5.2 | `quadratic_linear_design` | Ground cardinality, family cardinality, four-element containment, linearity |

Algorithm extraction, output tree syntax, and O(n^5)/O(n^4) accounting are proved in prose and checked in the prototype, rather than claimed as a formal machine-cost theorem. This boundary is separate from the exact numbered formal claims.

## Certificate trust and review

An accepting leaf names a profile matching every observed position. A rejecting leaf names a local constraint for which no profile matches the current partial assignment. A branch covers all three values. `certificate_sound` proves this recursive checker sound by induction. Generated checks use `decide +kernel`, not native evaluation or an added axiom. The Python checker traverses the supplied certificates exactly.

An independent agent reviewed the patching argument, model transfer, generic certificate proof, and algorithm accounting and reported no mathematical or semantic blocker. Root independently generated unrooted graphs by edge subdivision and used shortest-path four-point quartet tests: the 15 and 105 literal profile sets match; full-minus-one triplewise-compatible tables are exactly tree restrictions; the counterexample has all 286 triples compatible and maximum score 12/13. Source inspection found and corrected equality-transport directions and public-definition visibility. All Lean source remains uncompiled; elaboration and dependency closure are pending.

## What remains open

The theorem does not classify nonlinear missing patterns. Some such patterns are harmless, while the explicit intersection-two pattern fails. Extending beyond linearity requires criteria that control simultaneous holes in six-taxon restrictions or a different global gluing mechanism. The counterexample rules out replacing the universal pairwise overlap bound one by two. No extremal claim about the number of holes is made.
