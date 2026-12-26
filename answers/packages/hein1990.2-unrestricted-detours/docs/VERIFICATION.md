# Published resolution, claimed extension and executed verification

Review date: December 1, 2026. The historical near-optimum investigation
proposal has a published regular-fork method; the exact unrestricted
unit-edit results in this package remain our **Claimed** extension.

## Original source and published method

[Hein (1990)](https://doi.org/10.1016/0076-6879(90)83041-7), Discussion
p.644, proposes using near-optimum graph comparison to investigate
sequences almost between two sequence sets. Equations 2–4, pp.629–631,
give the underlying sequence-graph framework. Original published PDF
SHA-256: `3d1539aba00fca89da466a79234338571d5e38737547250b4603f037f257aed7`. This is a further-work method proposal, not
an explicit demand for an exact unrestricted center-language recognizer.

[Schwikowski and Vingron (2003)](https://doi.org/10.1016/S0166-218X(02)00288-3),
Section 6, supplies weighted detour graphs for that proposal. The
[author preprint](https://citeseerx.ist.psu.edu/document?doi=5eef4c6c662a3063d4292d5eead50412302ac525&repid=rep1&type=pdf)
was directly inspected at Definition 8, Corollary 3, Definitions 9–12,
Theorems 4–6 and Corollary 7. It explicitly restricts centers to regular
forks, where each center letter consumes at least one endpoint letter.
Its product graph represents those alignments, projects center labels
and filters edges using shortest-prefix/suffix scores. The filtering
retains every regular near-optimal path but may also retain longer
paths, with weights still attached. These statements support a published
implementation of Hein’s original investigation proposal. They do not
establish an exact unrestricted-language representation.

The published construction was checked separately from the new Lean
targets. It is credited literature, not claimed as a new method of this
package or as a kernel-checked formalization of the whole 2003 paper.

## Separate claimed unit-edit extension

The new model uses unit insertions, deletions and substitutions. It
constructs precisely all centers z with
`edit(z,X)+edit(z,Y)≤B` for finite input DAG languages and integer B.
It allows center letters aligned with two blanks. Removing them gives
a regular center and saves exactly two per removed letter; reinserting
them recovers the full language with that exact cost. Hence regular
forks already suffice at excess 0 or 1, but fail at 2 for two empty endpoints.
Budget layers give exact language recognition and a decreasing rank.
For binary alphabet and two equal endpoints `0^n`, the ordinary
epsilon-NFA state requirement at excess 2k is exactly `(n+1)(k+1)`.
These stronger statements are unpublished **Claimed** contributions.

The standard layered upper bound is prior work: [Ng, Rappaport and
Salomaa (2015), Proposition 2.2](https://people.cs.uchicago.edu/~timng/papers/neighbourhoods-dlt2015.pdf)
states the NFA size product and credits Povarov. Its surrounding
discussion describes cumulative-error copies. The accepting-run cut
method is the standard [Glaister–Shallit (1996)](https://cs.uwaterloo.ca/~shallit/Papers/nfa.pdf)
lower-bound technique. The specific binary rectangular lower bound is
claimed here; the method and general layered construction are credited.
Targeted searches found no earlier proof of the insertion characterization,
sharp threshold or this matching special-family lower bound. That is
bounded literature screening rather than proof of originality.

## Model and statement fidelity

Every original Lean file, including 27 public/private theorem/lemma
declarations, graph/alignment definitions, Challenge/Solution, pins and
Comparator configuration, remains byte-identical to the immutable
PR #538 snapshot. No proof repair, target weakening or added hypothesis
was required. A regularity implication in `Fork` applies only when its
Boolean parameter is true; `Fork false` allows all center letters.
The formal graph transition exactly deducts column costs, including
cost 2 when neither input advances. This makes rank decrease even there.

| Manuscript theorem | Original configured targets |
|---|---|
| 1: attained edit/fork minimum and insertion closure | pair_optimum, fork_optimum, unrestricted |
| 2: sharp regularity threshold | one_slack, two_slack |
| 3: exact product language and rank | graph_language, acyclic |
| 4: matching NFA state bounds | state_lower, state_upper |

The graph target fixes arbitrary input source/final vertices, so union
over such pairs covers multiple finals. Finite Cartesian-product state
counting, epsilon-input normalization, alphabet-edge enumeration, the
Python implementation and its complexity are explained or tested outside
the configured path-language and rank targets. The paper’s finite
acyclic setting is explicit; the corresponding algebraic targets often
hold more generally. No recoverability or desired-language conclusion
is assumed in place of the actual transition definitions.

## Executed checks

Original pins: Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The full build and all
nine exact-target axiom checks pass. Comparator accepts the unchanged
targets with con-ron, NanoDa and Lean default kernels. con-ron reports
3,085 accepted declarations. The enforcing `import all` audit checks
198 library/Solution declarations, including private and generated
helpers; only `propext`, `Classical.choice` and `Quot.sound` occur.
The nine Challenge proof holes are intentional and excluded. Actual
evidence hashes appear in `checks/kernel-verification.json`.

The independent checker passes 256 full-language comparisons on small
input graphs, including epsilon edges, empty words and multiple finals,
and the sharp slack-two example. Its oracle uses an independent
pairwise edit-distance dynamic program. These finite checks validate
implementation examples; the unbounded mathematical identities are
proved in Lean. Static checking validates all nine target signatures,
shared definitions, exact pins and official v0.4 metadata schema.

The imported question map associates `hein1990.2` only with #538.
Raw/canonical packages are provenance copies of one contribution.
External registry acceptance and human peer review have not occurred.
