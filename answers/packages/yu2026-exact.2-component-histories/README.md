# Coalescence-history distributions from tree components

This draft answers [yu2026-exact.2](../../../questions/yu2026-exact.2.json). It uses the tree components of Yu et al. to compute the joint law of gene-tree topology and population-edge assignments of mergers. The finite polynomial also supports optional marks for each lineage's route through each reticulation.

The model is a specified binary species network, finitely many distinct sampled lineages, edgewise Kingman coalescence, independent parent choices for each extant lineage, and a population of infinite duration above the root. Edge attachment vertices and population parameters decorate the component graph. The two messages leaving each reticulation use the same incoming collection of blocks.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit and scope](docs/RESEARCH.md)
- [Exact rational prototype](src/component_histories.py) and [checks](checks/verify.py)
- [Standalone pinned Palomar source](SUBMISSION.md)

The paper gives an arithmetic circuit and bounds its size via component boundaries and a cut-edge elimination order. The prototype expands the history coefficients explicitly, so it is intended for small sample sets. It uses the Python standard library. Call `history_law(edges, samples, gamma, mark_routes=True)` from `src/`, with directed arc keys, rational survival values, sample-label lists and the two normalized parent probabilities. Run `python -B checks/verify.py` for the exact synthetic tests.

Four Lean proof bodies are unfinished. The symbolic one-edge relation, normalized split, single-port gluing and coefficient bookkeeping have draft statements. The full network semantics, resources and graph construction are paper-level. Lean, Comparator and NanoDa were deferred.

Hao Yu, Michael Fuchs, Guan-Ru Yu and Louxin Zhang posed the question and supplied the component construction. The-Anh Vu-Le directed this draft. OpenAI Codex drafted the proof, prototype, checks and Lean statements using the cited coalescent literature.
