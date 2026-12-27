# Compatible hybrid-clade support on higher-level trees of blobs

Port-labelled blob templates give root-invariant hardwired hybrid clades on a fixed tree of blobs. A weighted product of template choices, conditioned on a common root, gives exact component support. The canonical centre counts each feasible choice once even when several roots are possible.

On a common scaffold, one strict-majority local predicate per blob can be extended to a feasible assembly. Two adjacent binary level-2 blobs give the obstruction at one half.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Python implementation](code/blob_support.py) and [exact checks](checks/verify.py)
- [Primary sources and model scope](RESEARCH_NOTE.md)
- [Verification](VERIFICATION.md)
- [Standalone Palomar source](palomar-source.zip) and [SHA-256](palomar-source.sha256)
- [Lean proofs](lean/BlobSupport/Verified.lean) and [Palomar metadata](lean/palomar/BlobSupport/formalization.yaml)
