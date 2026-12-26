# Theorem and verification audit

The original question concerns arbitrary nonbinary rooted trees on one leaf set, contraction display, and total reticulation budget. Lemma 1 applies to a relaxation where every cluster chooses a switching and builds a bounded-width host. Lemma 2 restores the requirement that all clusters of one tree use the same switching. Its proof preserves the visible symbols separately for every switching and allows several successive components with the same visible region. Theorem 3 gives a new constructive joint-parameter result. Proposition 4 gives an independent reduction on profiles with many distinct fully resolved inputs. Neither bound covers the whole published problem.

The external component witness selects its own donor positions and local trees. The auxiliary network used to encode cluster membership need only succeed on individual clusters. The rank-one family separates tree count and maximum outdegree from the new parameter. The zero-rank example gives unbounded width for the marked incidence construction. The manuscript does not supply a hardness reduction or a lower bound against other algorithms.

## Checks performed

- Tectonic built the five-page PDF, including cross-references. PDF text extraction and metadata checks ran.
- The Python tests directly generated all topologically ordered binary network DAGs on two through four taxa of rank zero and one. They compared optimal output rank, feasibility and actual returned-witness switchings for 1,052 profile/budget pairs; the four-taxon profiles include all single trees and pairs and a seeded sample of larger profiles. The independent near-saturation reduction agreed on the same inputs. The three mutually conflicting rooted triplets also yielded a rank-two witness.
- Static comparison matched the eight challenge, library and solution target signatures. The registry metadata and static Lean source-policy checks ran. Each substantive library theorem has a declared `sorry`. Challenge placeholders are counted separately.
- Review from a second research agent covered the leaf-sharing tree decomposition, the component projection and the two scope examples. Lean, Lake, kernel proof audit, and Palomar comparator execution were deferred.

The formal input is its laminar cluster hierarchy. A good input may include the empty hierarchy (a star) and has at least one taxon and row. The Turing machine conclusion prints an optimal witness under the supplied budget. The designated width depends on the chosen auxiliary network and representatives.
