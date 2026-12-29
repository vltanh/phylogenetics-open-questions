# Exact shape dominance for positional alignment costs

This draft addresses [wheeler2007.1](../../../questions/wheeler2007.1.json). For fixed profile rows and precomputed position-specific costs, hydrophobic gap-boundary modifiers and consistency support can share the exact projected sum-of-pairs objective. The new dominance test computes the maximum cost difference under a common suffix. Its state space consists of columns holding the first remaining residue of a row involved in a differing pair.

The [paper](docs/paper.pdf) gives the assumptions, proof, complexity and a family where exact pruning succeeds despite an arbitrarily large independent-pair bound. Wheeler's dissertation already implements and benchmarks exact consistency scoring. Recovery with both literal hydrophobicity and consistency has yet to be measured.

Run the synthetic verification with `python checks/verify.py`. See [sources](SOURCES.md), [verification](VERIFICATION.md), and the [standalone Palomar archive](submission.zip). Six Lean statements have unfinished proofs. The Lean build and Comparator were deferred.

The-Anh Vu-Le directed the research. OpenAI Codex developed the proof draft, executable check and formal statements. Travis Wheeler and John Kececioglu posed the original question. Apache-2.0 applies to this package.
