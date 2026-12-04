# Joint topology and inheritance scoring for a rooted gall

This draft addresses [dimple.3](../../../questions/dimple.3.json). It finds the exact joint maximum of a saturated, smoothed rooted-triplet pseudo-likelihood over the hybrid port, two parental attachment orders and an inheritance grid in a single rooted gall. The same subset program gives an upper certificate for fixed-length MSNC scoring, including the unsmoothed unit-edge case. A finite-length and inheritance-discretization bound quantifies the smoothed approximation.

- [TeX source](docs/paper.tex) and [draft paper](docs/paper.pdf)
- [Exact solver](code/joint_gall.py) and [verification](VERIFICATION.md)
- [Source and prior-work audit](RESEARCH_NOTE.md)
- [Standalone Palomar source](palomar-source.zip) and [checksum](palomar-source.sha256)
- [Draft Lean model](lean/JointGall/Model.lean) and [Palomar metadata](lean/palomar/JointGall/formalization.yaml)

The candidate domain is one isolated gall with one sampled taxon per port. The result does not assume the native backbone or a known hybrid label. A four-taxon example shows a likelihood gap when the optimal standalone tree has to be displayed. Guang and coauthors posed the question. The-Anh Vu-Le directed the research. OpenAI Codex drafted the paper, reference, checks and Lean statements. Eight Solution proofs are unfinished. Lean and Comparator were deferred.
