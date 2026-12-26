# Induced contact-map patterns made of ladders

**Partial answer to [gramm2003-consensus.26](../../../questions/gramm2003-consensus.26.json).** A single idealized parallel or antiparallel ladder gives NP-complete and W[1]-hard unary APS on unrestricted ordered hosts, even when no vertex is isolated. On a host with at most one contact at each vertex, an exact polynomial algorithm recognizes any sequence of disjoint ladder blocks and returns an occurrence. The two cases preserve both edges and nonedges.

[Draft PDF](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Source comparison and proof inventory](RESEARCH.md) · [Standalone Palomar source archive](submission/palomar-source.tar.gz)

Run `python checks/verify.py` from the package directory. The replay compares the hardness reduction against Independent Set, and the greedy algorithm against exact ordered embedding enumeration. It verifies the returned embeddings as well as feasibility.

The standalone Lean project pins Lean 4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Four library proofs remain unfinished. The matching Challenge and Solution files represent the reductions and greedy feasibility criterion. Lean compilation and Comparator were deferred.

Jens Gramm posed the problem and developed the related non-induced algorithm. Wolfgang Kabsch and Christian Sander define the bridge-ladder structures that motivate the patterns. The-Anh Vu-Le directed this work. OpenAI Codex drafted the arguments, manuscript, checks and Lean project.
