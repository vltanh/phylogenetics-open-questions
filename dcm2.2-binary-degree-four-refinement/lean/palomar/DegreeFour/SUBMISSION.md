# Submission coordinates

Repository: `https://github.com/vltanh/phylogenetics-open-questions`

Project path: `dcm2.2-binary-degree-four-refinement/lean`

Configuration: `palomar/DegreeFour/comparator.json`

Metadata: `palomar/DegreeFour/formalization.yaml`

Challenge: `DegreeFour.Challenge`; Solution: `DegreeFour.Solution`.

Use the immutable commit of the PR when submitting; obtain it with `git rev-parse HEAD`. The package deliberately does not invent a commit identifier before the integration commit exists.

## Current verification boundary

The mathematics has been reviewed by agents; exact independent computations, static statement/definition checks, and metadata-schema validation have passed. Lean compilation, proof-axiom evaluation, Comparator, and NanoDa have not been run. Submission metadata explicitly records this draft status. No external registration or acceptance is claimed.

## Machine verification commands

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/DegreeFour/comparator.json
```

The only deliberate theorem holes are in the independent Challenge. Main proof files and the Solution contain no admissions. The copied definitions in the Challenge can be checked against `DegreeFour/Defs.lean` with:

```sh
python3 scripts/check_package.py
```

The score-budget theorem is the formal primary result. Its NP-completeness consequence additionally uses the cited classical Fitch/parsimony equivalence, the representation of graph refinements by local ternary expansions, and published Independent Set hardness. See the paper and README for the exact boundaries.
