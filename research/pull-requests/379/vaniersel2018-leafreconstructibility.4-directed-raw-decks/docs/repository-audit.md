# Repository audit and selection

Audit date: 2026-11-29 (America/Chicago).
Initial main revision: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.
Catalogue blob: `07a767ade1c4ef0f7ec40269fc426064d3d2d1f1`.

## Search scope

The initial audit parsed all 35 category rows (32 theoretical), inspected the complete main tree, enumerated 307 visible branches and 285 open/closed pull requests, searched their titles/bodies/head references and targeted commit messages, and read relevant generic combinatorics, theory, network and identifiability ledgers. This is a targeted audit of available evidence, not a claim to have read every historical line or deleted branch. Literature review is recorded separately in each package.

## Excluded work

- `czabarka2017.1` and `dossouolory2019-inducibility.1/.3/.4`: existing binary five-leaf inducibility package.
- `czabarka2017.2`: a hidden prior attempt is explicitly recorded in [COMBINATORICS_ROUND2.md](https://github.com/vltanh/phylogenetics-open-questions/blob/d74f23db7af09d94a9069fe45a4b76492c777604/COMBINATORICS_ROUND2.md). The rooted-quartet package also treats a special case. It was excluded despite its empty draft field.
- `clifton2023.1/.2`: existing universal-tree height and minimum-size projects.
- `clifton2025.1`: existing reconstruction-bound project.
- `clifton2025.3/.4`: existing growth/deck-cardinality project and [PR #1](https://github.com/vltanh/phylogenetics-open-questions/pull/1).
- `clifton2025.2`: substantial methodological overlap with the existing reconstruction project.

The catalogue already identifies `czabarka2017.4` and `vaniersel2018-leafreconstructibility.1/.2/.3` as resolved by literature; these were not presented as new open problems.

## Selected questions

1. `dossouolory2019-inducibility.8`: exact four-leaf inducibility for every host branching bound greater than three. No prior repository approach was found; the existing five-leaf manuscript has no ternary/general-arity treatment.
2. `vaniersel2018-leafreconstructibility.9`: a Kelly-type identity for leaf-supported topological subgraph counts. Prior tree-deck double counting is relevant background but does not establish this network-suppression theorem. No recorded network Kelly-lemma attempt was found.
3. `vaniersel2018-leafreconstructibility.4`: directed raw leaf decks. No prior repository approach was found. The exact deletion convention is material: published counterexamples for cleaned subnet restrictions cannot silently be used for raw deletion cards.

Each question is developed in a separate directory and pull request. Original mathematical claims, partial results, literature results and uncompiled formal drafts must be distinguished in the package status.

## Publication-time refresh

A final all-state PR search on 2026-11-29 (America/Chicago) inspected the 100 newest returned PRs through #332, including every PR after the initial #285 audit. Titles and bodies were checked for the three selected identifiers, Kelly/topological counting, directed raw decks, the four-leaf ternary target, and the proposed inducibility constant. The only matching new PRs were this investigation’s own #294 and #330. No competing approach to the selected questions was found in that refresh.
