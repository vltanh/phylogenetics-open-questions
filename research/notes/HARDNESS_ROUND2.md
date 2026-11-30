# Hardness research: second parallel batch

Research date: 29 November 2026. The requested `random-notes/questions.tsv` is
`questions.tsv` in this repository checkout. Packages follow
`fischer2025-perfect.3-fixing-taxon-extremum/`.

## Selection and priorities

The first screen favored old theoretical questions with an explicit model and
a plausible short reduction or obstruction. Existing open research PRs were
checked before assigning work. Three agents worked on alignment, tree, and
network questions while the coordinating agent handled missing-data separators.
The alignment track pivoted after its indel-LP route stalled; the network track
discarded a generic oracle observation in favor of the stronger editing result.

| Priority | Question | Why it was worth pursuing | Outcome and remaining scope |
| --- | --- | --- | --- |
| 1 | [kececioglu1993.5](../../drafts/kececioglu1993.5-greedy-trace-obstruction/) | A 1993 practical approximation question with an explicit greedy rule. | A family with a unique forced greedy prefix and approximation ratio at most `144/[n(n−1)]`. It disproves the stated heuristic's constant guarantee. Unspecified simple variants remain open. |
| 2 | [gusfield2010.2](../../drafts/gusfield2010.2-missing-data-separators/) | A fixed-state enumeration bound has an immediately testable output-size obstruction. | Binary feasible partial matrices have exactly `2^r` legal minimal separators of a specified pair. This rules out the stated polynomial explicit-enumeration extension; compact formulations and extra coverage promises are not excluded. |
| 3 | [gei2017.1](../../drafts/gei2017.1-directed-fitch-completion/tournament-editing/) | Editing is a central modification problem; cotrees allow constructive rounding. | Tournament Fitch editing, and every cotree class containing orders, has optimum `2 FAST`. This gives the editing hardness consequence and preserves approximation factors. General-input deletion remains open here. |
| 4 | [jansson2023.2](../../drafts/jansson2023.2-consistent-triplet-hardness/) | More recent, but an exact characterization could settle all fixed internal-node counts at once. | Compatible-input `q`-MAXRTC is NP-complete and APX-hard for every fixed `q≥2`, through exact cut identities. `q=1` is trivial. |

These are draft mathematical results, not claims of publication priority.
Question statuses are `claimed` for the triplet and literal separator questions,
and `partial` for the broader Fitch-modification and greedy-variant questions.

## Strengthening achieved

- **Alignment:** only one sequence has length two; all others have length one.
  Every sequence pair has at most one alignment edge. Positive integer weights
  differ by at most a factor of four. Tie breaking cannot rescue the forced
  prefix, and the bound permits arbitrary behavior after that prefix.
- **Separators:** both states of every character occur, rows are distinct and
  observe exactly two characters, the matrix-derived graph is connected, and
  filling missing entries by zero gives a perfect phylogeny on a star. All
  minimal separators of the distinguished pair are classified, not merely a
  constructed subfamily.
- **Fitch editing:** the proof handles arbitrary cotree shapes and bijective
  leaf labels, literal directed-arc edits, symmetric nonnegative integer pair
  prices, all budgets, and every class between orders and directed cographs.
  A quadratic-operation rounding tool is included. The unweighted tournament
  restriction inherits the known FAST PTAS; it is not claimed APX-hard.
- **Triplets:** reverse maps cover arbitrary output trees, including separated
  private pairs. The forward maps enforce exactly `q` internal vertices. The
  input is a genuine set of distinct triplets with a supplied height-two
  consistency witness. For `q=2,3`, each taxon occurs at most six times.

## Stalled or discarded approaches

**`chindelevitch2006.2`, indel-parsimony LP approximation.** The alignment agent
explored the interval-event formulation on small four-taxon binary trees.
The exploratory computations did not provide either a growing integrality-gap
family or a constant-factor rounding theorem. A small gap is not a resolution
of the open approximation question. The route was parked and the agent moved
to the 1993 greedy heuristic. Its package records the precise model and limits
of the abandoned experiment.

**`habib2013.1`, uniqueness of minimal cograph sandwiches.** The screened idea
used repeated feasibility queries to identify forced edges and test whether
their intersection is itself feasible. This is a generic observation about
inclusion-minimal feasible sets, with doubtful novelty. It gives no result on
minimum-cardinality editing or the separate interval-sandwich problem. The
network agent moved to tournament Fitch editing.

The earlier [hardness PR #22](https://github.com/vltanh/phylogenetics-open-questions/pull/22)
already contains parsimony, sparse quartet, expected-subtree, network-orientation,
and Fitch-addition work. This batch does not repeat those packages. Its Fitch
editing extension lives under the same question directory so the two batches
can be combined without creating competing directories for one question.

## Review and reproducibility

Each package contains a manuscript PDF/TeX, canonical Lean definitions and proof
source, independent Challenge/Solution targets, pinned dependencies, Comparator
configuration, v0.4 metadata, an axiom-audit script, and executable finite checks.
The package READMEs give exact replay commands and paper-to-Lean maps.

All Lean is **source-reviewed and uncompiled**. There are no proof placeholders
or problem-specific axioms in the proof libraries or Solutions. Deliberate
Challenge holes state the submission problems. Source-integrity checks compare
the definitions and theorem headers; they are not substitutes for elaboration.
Lean, the axiom printer, Comparator and NanoDa have not been run. The packages
are prepared for submission and have not been submitted or accepted.

The independent checks use literal objects rather than the claimed optimality
identities: observed matrices and graph searches, rooted trees and child paths,
marked-tree xenology relations, and weighted alignment edges and legal columns.
The recorded reports are linked from each package. Mathematical source review
also checked the exact original questions, the greedy-rule interpretation,
all internal-node counts, and the literal cost/model bridges. Manuscript PDFs
were rendered and visually inspected.

The complexity deductions cite classical source-problem hardness and algorithm
results. The triplet hierarchy/tree representation theorem and the Fitch cotree
characterization are explicitly external. Runtime and complexity-class semantics
are not formalized. The separator package covers every finite construction claim.

Priority remains unconfirmed. In particular, weighted-confidence Fitch hardness
was already published in 2023, and only the abstract of the expanded 2026 paper
was accessible. The Fitch draft does not assert that the later paper omits its
tournament identity. The separator graph construction is standard; its claimed
contribution is the explicit partial-character realization and formal draft.
