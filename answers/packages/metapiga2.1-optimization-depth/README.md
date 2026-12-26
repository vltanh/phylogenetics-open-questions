# What partial optimization can change in a topology likelihood barrier

Read the [draft paper](docs/paper.pdf). The result compares profiled
and joint topology–parameter likelihood barriers for the same start
and target topologies and the same topology moves. It also gives
sharp barriers from score intervals and a strict JC4 quartet
example. It leaves empirical performance of whole optimization
algorithms open.

Run `python3 checks/verify.py` to check the six rational likelihoods
and compare widest-path and threshold certificates against exhaustive
endpoint assignments on 220 small graphs.

The released IQ-TREE 2.3.6 binary reproduced the log likelihoods
for the six states. To reproduce this check, use the official
Linux Intel archive with SHA-256
`47389ea3b32c5fb61fba1a2b65c0ea057467d71f39a51fc4c4624927f200786d`.
From a scratch directory run `python3 /path/to/checks/emit_iqtree.py`.
For each generated tree, run
`iqtree2 -s input.fasta -te tree-2-1.nwk -m JC -blfix -nt 1 --seed 379 --prefix check-2-1`
with the file and prefix names set to the corresponding indices.
The MetaPIGA Linux download links returned HTTP 403 and 404 in the
source audit, so native validation used IQ-TREE's fixed-state
likelihood evaluator. [IQ-TREE release](https://github.com/iqtree/iqtree2/releases/tag/v2.3.6)

The standalone Palomar archive includes TeX/PDF, the rational
checker and pinned Lean 4.37.0-rc1 with Mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
Six proof bodies remain unfinished. Lean and Comparator were deferred.
