# Independent review record

Date: 2026-11-29. Review performed by OpenAI ChatGPT agents; no human peer review is claimed.

## Mathematical and source review

The root and classical research agents independently reviewed the actual NJ state, Q criterion,
standard reduction, exhaustive choice traces and output splits. They checked the rational
certificate predicate, its real sum-of-squares separation argument, and the passage from a
literal boundary counterexample to the greatest safe squared radius. The paper now follows the
same complete trace-certificate route; the seven orbit representatives and quartet profile
calculation explain the certificate construction.

The classical agent separately replayed every boundary witness and an error multiplier of
1.000001 using literal distance matrices. Every prescribed pair minimized Q, each input remained
positive, and each completed output contained a false split. The root also independently replayed
six-taxon graph witnesses with exact fractions and checked the original article's norm and edge
conventions. The five-taxon correction is specific to its stated unordered-pair norm.

The one five-taxon and two six-taxon binary shapes are modeled by explicit canonical split
metrics. Classification and relabelling are elementary paper interpretations, not an additional
Lean theorem about arbitrary graph datatypes. The unrestricted problem above six taxa is open.

## Completed checks

- Independently reran `python -B checks/verify.py`: 1,900 trace cases, 1,869 incorrect traces,
  57,310 literal selection rows, nine graph boundary/near-boundary runs, and complete labelled
  tree enumeration (15 on five taxa, 105 on six taxa).
- `python -B lean/scripts/sync_interfaces.py --check`: 14 exact statement interfaces, literal
  independent definitions, and no source admissions in library/Solution.
- Validated metadata against the official formalization.yaml v0.4 JSON schema. Actual axiom
  extraction is unrun and the optional actual-axiom list is omitted.
- Compiled the LaTeX paper and rendered every page for visual inspection.
- The archive builder verifies every archived byte and records SHA-256 hashes.

## Pending validation

Lean elaboration/compilation, kernel validation, executable axiom inspection, Comparator and
NanoDa were not run, as requested. The complete finite `decide` proof drafts are intended for
kernel evaluation but have not been executed. Exact Python checks do not replace Lean validation.
The prepared audit accepts only `propext`, `Quot.sound` and `Classical.choice`.

Original sources and nearby prior work are recorded in RESEARCH.md. Historical novelty remains
provisional pending specialist literature review. No external submission is claimed.
