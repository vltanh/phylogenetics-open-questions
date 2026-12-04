# Sharp correction bounds for selected rooted subnetworks

This draft addresses [dimple.4](../../../questions/dimple.4.json). The smallest triple coverage multiplicity is the exact Hamming distance of indexed rooted subnetwork profiles for recoverable binary level-at-most-two and binary orchard networks, with the true tree of blobs available. A local trinet majority reconstructs and revises the observations whenever (2t+e<d), with (t) errors and (e) erasures. The draft gives an exact weighted ambiguity threshold after known erasures.

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Weighted decoder and gall reference](code/subnetwork_repair.py)
- [Source and prior-work audit](RESEARCH_NOTE.md)
- [Verification](VERIFICATION.md)
- [Standalone Palomar archive](palomar-source.zip) and [SHA-256](palomar-source.sha256)
- [Draft Lean model](lean/SubnetworkRepair/Model.lean) and [Palomar metadata](lean/palomar/SubnetworkRepair/formalization.yaml)

The reference implements the full correction path for rooted galls. The theorem for the wider classes uses published full-trinet reconstructors. Guang and coauthors posed the question. The-Anh Vu-Le directed the work. OpenAI Codex drafted the paper, proofs, reference, checks and Lean. Seven Solution proofs are unfinished and Lean and Comparator were deferred.
