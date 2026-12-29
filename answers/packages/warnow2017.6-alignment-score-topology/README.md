# Alignment scores can vary independently of the inferred tree

This draft addresses [warnow2017.6](../../../questions/warnow2017.6.json).
It gives the sharp limiting SP/TC region for gapless references,
with arbitrary inferred topologies for the same input strings
under parsimony and common-mechanism Jukes–Cantor likelihood.
It also gives a certificate for the number of missed reference
splits in a parsimony tree.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Source and prior-work notes](RESEARCH.md).
- [Exact checks](checks/verify.py). Run `python3 checks/verify.py` from this directory.
- [Draft Lean source](lean/AlignmentScores/Main.lean) and [standalone Palomar source](submission.zip).
  Lean is pinned to `leanprover/lean4:v4.37.0-rc1` and Mathlib
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
  All five proofs are unfinished and labelled in the
  [Palomar metadata](lean/palomar/AlignmentScores/formalization.yaml).
  Lean compilation and Comparator are deferred.

The examples separate the structural reasons for score reversals from
empirical attribution on the original Indelible data. The certificate
uses a specified reference tree and measures parsimony error.

Tandy Warnow posed the question. OpenAI Codex developed the result,
manuscript, checks and Lean draft under research direction from vltanh.
