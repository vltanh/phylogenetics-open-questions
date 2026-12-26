# Saturation is not necessary for triplet-defined level-1 networks

**Question:** `gambette2017-challenge.2` in the *Combinatorial reconstruction* catalogue.

**Status:** The counterexample and minimum defining-set proof were reviewed against the source paper and checked by exhaustive enumeration. Lean builds five finite certificates. The full graph proof is in the manuscript.

## Main result

A concrete rooted binary level-1 network on five labeled leaves is **4-outwards and non-saturated**, but is uniquely determined under **inclusion** of its displayed rooted triplets among *all* binary level-1 networks (excluding 3-cycles, as in the source). Explicitly, it is defined by only

`01|2, 02|4, 04|3, 24|0, 34|2`.

**Five is optimal** for this network: five explicit nonisomorphic competitor networks have pairwise-disjoint sets of triplets missing from the 15 displayed by the target. Any defining set must exclude all five competitors, hence requires at least one missing triplet from each of five disjoint sets. The target is also uniquely determined by its **softwired cluster** system, through the original authors' cluster-to-triplet implication. This negates the proposed converse to their saturated-and-4-outwards sufficiency theorem.

The paper proves uniqueness by a **24+10** finite reduction: the four core triplets rule out a cherry, an outgroup above a gall and a gall with all side leaves on one arm, then select one of 24 remaining labeled four-leaf galls, and the fifth triplet selects exactly one of ten legal leaf-attachment positions. A separate, undeduplicated enumeration corroborated the result across 105 rooted trees, 3,300 one-reticulation constructions and 4,320 two-reticulation constructions (7,725 candidates). Direct gall decomposition independently confirmed uniqueness among 153 four-taxon and 2,880 five-taxon networks up to leaf-label-preserving isomorphism.

This is **not** a characterization of all uniquely defined level-1 networks and does not improve general triplet reconstruction complexity. The old question's proposed equivalence receives a negative answer; a positive replacement characterization remains open.

## Contents

- [`docs/paper.pdf`](docs/paper.pdf), [`docs/paper.tex`](docs/paper.tex) — six-page manuscript and its LaTeX source, figure, complete mathematical proof and prior-work section.
- [`lean/GambetteSaturation/`](lean/GambetteSaturation/) — five finite certificates (4-leaf labeled patterns, 10 leaf attachments, 5 competitor omissions).
- [`lean/palomar/GambetteSaturation/`](lean/palomar/GambetteSaturation/) — independent Challenge/Solution, Comparator config and v0.4 metadata.
- [`docs/PAPER_LEAN_MAP.md`](docs/PAPER_LEAN_MAP.md) — honest correspondence: network classification and minimum-set theorem remain paper-level, NOT kernel-verified.
- [`checks/network_model.py`](checks/network_model.py), [`checks/verify.py`](checks/verify.py) — network generation, displayed triplets, minimality witnesses, and repeatable exact finite checks.
- [`research/five_competitors.json`](research/five_competitors.json) — complete vertices and arcs of five nonisomorphic competitors.
- [`research/AUDIT.md`](research/AUDIT.md), [`research/source-question.tsv`](research/source-question.tsv) — question, literature and repository-history audit.
- [`palomar-submission.zip`](palomar-submission.zip), [`palomar-submission.sha256`](palomar-submission.sha256), [`MANIFEST.sha256`](MANIFEST.sha256) — reproducible Palomar source handoff, not an actual submission.

## Reproduce and independent checking

```sh
python3 -m pip install networkx pyyaml
python3 checks/verify.py
python3 checks/verify_decomposition.py
# Split the longer complete network search if desired:
python3 checks/verify.py --full 0 35
python3 checks/verify.py --full 35 70
python3 checks/verify.py --full 70 105
python3 checks/validate_package.py
python3 checks/build_package.py --check
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The pinned Lean build and axiom audit passed for all five targets. The Challenge contains five intentional proof holes. Comparator and NanoDa replay, external peer review and Palomar submission remain pending.

## Literature and novelty

Gambette–Huber–Kelk (2017, DOI:10.1007/s00285-016-1068-3) explicitly pose the characterization question, prove the saturated 4-outwards sufficient result, and provide the gall-count bound used here. Previously attempted but stopped screening of this question in the repo's `neighbor-net.1` research note is disclosed in `research/AUDIT.md`. PR #194 concerns a *different* Gambette question about split-multiplicity reconstruction; it is not duplicated.

Paper, Lean, and tests are AI-assisted research drafts directed by The-Anh Vu-Le. No original-author endorsement or novelty-priority guarantee is asserted. Apache-2.0 license.
