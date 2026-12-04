# Exact uniform binary-network sampling by tree components

This draft answers [yu2026-exact.1](../../../questions/yu2026-exact.1.json). It samples unranked, leaf-labelled rooted binary networks with a prescribed number of taxa and reticulations. The distribution is exactly uniform on isomorphism classes in the fixed tier.

The sampler allocates taxa and placements by exact integer count weights from the tree-component graph. Component trees independently reject prohibited cherries, with acceptance probability at least two thirds whenever the component has a valid placement. A final automorphism correction removes the bias from temporary reticulation labels and parent-slot orders.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit and scope](docs/RESEARCH.md)
- [Sampler](src/component_sampling.py) and [exact checks](checks/verify.py)
- [Pinned standalone Palomar package](SUBMISSION.md)

Run `python -B checks/verify.py`. To draw a sample, put `src/` on the Python import path and call `ComponentSampler(n, r).draw()`. An optional Python random-number generator supports reproducible tests. The output gives a stem root, directed arc list and vertex-to-taxon labels. The preprocessing rejects an empty tier. Integers are exact. Runtime is linear in the number of taxa in the fixed-reticulation arithmetic model; the dependence on reticulation count and integer operation sizes governs practical performance.

Hao Yu, Michael Fuchs, Guan-Ru Yu and Louxin Zhang supplied the question and component graph method. The paper credits the existing cherry, generating function, and symmetry calculations. The-Anh Vu-Le directed the draft. OpenAI Codex drafted the algorithm, proof, exact code and checks, and Lean statements. Four Lean proofs remain unfinished. Lean, Comparator and NanoDa were deferred.
