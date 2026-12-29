# Exact compartmentalization under maximum parsimony

Partial answer to [warnow2005.9](../../../questions/warnow2005.9.json). The [draft paper](docs/paper.pdf) gives the proofs and constructions. Its source is [paper.tex](docs/paper.tex).

A fixed pendant compartment has an exact one-edge metric cost table. The paper gives a necessary and sufficient condition for using an ordinary placeholder that permits several ancestral states, which holds automatically for unit-cost parsimony. A five-taxon example shows that resolving the state ties before looking at outside data can reverse the preferred quartet.

An uncertain inside topology instead gives the lower envelope of its individual topology profiles. The paper characterizes exact set-valued placeholders by a covering condition and gives a two-site counterexample. A fully observed construction with six leaves and three binary sites per block shows that an explicit list of individually contracted legal topologies can require all \(3^k\) entries. The construction itself factors by block.

The results concern exact parsimony scores conditional on specified monophyletic groups. Choosing the groups, quantifying biological inference error, and practical comparison with disk covering are still open in this draft.

## Checks and sources

Run `python checks/verify.py` for the independent finite checks. The source audit uses Warnow's original §1.8 and Mishler's detailed description of the hypothetical-ancestor and constrained-topology variants. Maddison, Donoghue and Maddison's global parsimony result, p. 93 and Appendix 3, predates the fixed unit-cost equivalence. The paper also cites the earlier simulation and 18S plant study.

The Lean project uses `leanprover/lean4:v4.37.0-rc1` and Mathlib at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Its ten unfinished theorem bodies are explicit. The mathematical examples and claims are drafted over finite state spaces, exact messages and represented rooted topologies. `palomar-source.zip` carries a pinned standalone Lean source project. Lean and Comparator compilation were deferred. `palomar-source.sha256` records the source archive digest.

Warnow posed the question. Mishler proposed the biological method. See the paper for earlier mathematical and empirical credit. Research was directed by The-Anh Vu-Le, with mathematical, computational and formalization work by OpenAI Codex.
