# Probabilistic consensus: independence, shared randomness and restriction

**Catalogue status: Partial. New obstruction theorems: Claimed.**

Question `delucchi2020.3` asks whether probabilistic consensus can satisfy
probabilistic versions of Pareto and stability. The original question leaves
those probabilistic axioms unspecified. This package now gives three precise
answers, extending the original independent-call result in PR #333.

1. **Independent calls force determinism.** Every finite stochastic binary
   operation that is commutative, unanimous and associative under independent
   composition is a deterministic semilattice operation. The published
   Delucchi–Hoessly–Paolini five-taxon obstruction therefore transfers to this
   model; that deterministic theorem remains an explicit external input.
2. **Shared randomness permits associative consensus.** Reuse one uniformly
   random priority order and select its minimum input. Every seed is a
   conservative semilattice; all groupings agree pathwise, the laws are neutral,
   and every unanimous feature is preserved. The priority/minwise construction
   is classical and is credited, not claimed as a new sampling algorithm.
3. **Exact restriction conflicts with repetition invariance.** Three explicit
   binary trees on four taxa show that an anonymous, neutral-in-law,
   repetition-invariant method cannot combine exact marginal restriction with
   probability-one rooted-triple Pareto. Symmetries give event bounds `1/3` and
   `1/2`; a cluster cover gives a Pareto probability at most **5/6**. Under
   probability-one Pareto, at least one of two restriction errors is at least
   **1/12 in total variation**. This includes arbitrary coupled laws and
   unresolved outputs, with no optimization certificate or previous
   impossibility theorem used in the proof.

The third statement assumes **repetition invariance** and **exact equality of
restriction marginals**. The original authors' extension stability is a weaker
refinement relation. Its probabilistic coupling versions remain unclassified;
the catalogue question is therefore still **Partial**.

Ordinary empirical input sampling preserves multiplicities and commutes exactly
with restriction, but fails repetition invariance. Retaining a sampled tree and
its count gives classical associative reservoir pooling. These familiar positive
rules help identify which assumptions matter.

## Deliverables

- [Paper](docs/paper.pdf) and [paper source](docs/paper.tex), with complete proofs.
- [Lean source](lean/StochasticConsensus.lean), with literal probability laws,
  binary input hierarchies, restrictions, relabelings and explicit witnesses.
- [Source and novelty audit](docs/SOURCES.md).
- [Paper–Lean correspondence](docs/CORRESPONDENCE.md).
- [Exact finite checks](checks/verify.py) and [results](checks/verification.json).
- Independent [Palomar Challenge](lean/palomar/StochasticConsensus/Challenge.lean),
  [Solution](lean/palomar/StochasticConsensus/Solution.lean),
  [Comparator configuration](lean/palomar/StochasticConsensus/comparator.json)
  and [v0.4 metadata](lean/palomar/StochasticConsensus/formalization.yaml).
- [Submission instructions](docs/PALOMAR.md), [source audit](checks/source_audit.json)
  and reproducible archive/manifest in `submission/`.

## Verification boundary

Lean is source-reviewed and **uncompiled**, as requested. No kernel acceptance,
executed axiom audit, Comparator run, Palomar submission or human peer review is
claimed. The four-taxon proof has literal tree encodings and no external
impossibility hypothesis. Only the separate five-taxon application invokes the
published deterministic obstruction explicitly.

Exact checks cover 8,728 probability tables, 1,920 empirical pushforwards,
444 unanimous-feature cases and 3,375 pooling identities. New checks cover all
24 priority seeds on four states, 1,536 associativity identities, 5,400 grouping
identities and 360 neutrality comparisons. All 26 rooted four-taxon hierarchies,
including 15 binary hierarchies, certify the witness, its three profile
symmetries, cluster cover and 312 restriction/triple comparisons.

The submission source audit checks 36 matching Challenge/Solution targets,
zero admissions in the proof sources, literal generated definitions, pinned
dependencies and valid v0.4 metadata. The Challenge's 36 intentional target
placeholders are not proof admissions. The full source of the related 2024
*Probabilistic groupoids* paper remained unavailable; publication-priority review
is incomplete and is not claimed otherwise.


## New joint-stability addendum (November 30, 2026)

A persistent, uniformly random priority order over **input occurrence identifiers** provides pathwise associative grouping and exact taxon-restriction equality simultaneously with probability-one rooted-triple Pareto, anonymity in law and neutrality. It retains the winning occurrence ID/priority and is not repetition invariant. Sampling itself is classical; the result is a precise axiomatic coupling, not a new sampling algorithm. See [the paper addendum](docs/occurrence_priority_addendum.md), [Lean proof draft](lean/StochasticConsensus/OccurrencePriority.lean), and the seven-target [Palomar supplement](lean/palomar/OccurrencePriority/). The original question remains **Partial** and Lean is uncompiled.
