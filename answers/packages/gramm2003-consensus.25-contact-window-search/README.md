# A bounded search tree for contact-map overlap with sparse candidate windows

**Answer to [gramm2003-consensus.25](../../../questions/gramm2003-consensus.25.json) in its permitted structurally restricted setting.** The problem is ordinary ordered-graph Contact Map Overlap. If a score misses $a$ contacts of the source and $b$ of the target, let $k=a+b$. After isolated vertices are removed, candidate images of a source contact lie in a window of at most $(2k+1)^2$ positions. The exact solver branches on the $t$ source contacts with more than two candidates and solves a Vertex Cover instance above its LP bound for the rest. This gives fixed-parameter tractability in $k+t$. If each source contact has at most two candidates, the deficit alone suffices. The class includes maps with nested and crossing contacts.

[Draft PDF](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Prior work and checks](RESEARCH.md) · [Standalone Palomar source archive](submission/palomar-source.tar.gz)

Run `python checks/verify.py` from this package directory to compare the reduction against complete ordered-injection enumeration. The replay's Vertex Cover routine is exhaustive and is for small examples. The stated parameterized running time uses the published Vertex Cover above LP branching algorithm.

The standalone Lean project pins Lean 4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Five theorem bodies remain unfinished. Lean compilation and Comparator were deferred.

Jens Gramm posed the question. The cited authors supply the ordered graph model, compatibility graph and branch subroutine. The-Anh Vu-Le directed the work. OpenAI Codex developed the window and reduction and drafted the proofs, finite checks and Lean statements.
