# FastMulRFS under homogeneous duplication and loss

This partial answer to `fastmulrfs.2` proves inconsistency on a seven-species ultrametric tree with one root copy, independent and identically distributed gene families, and the same positive duplication and loss rates on every edge. The score reversal persists for the release's four-species filter and when all seven species are required. A ten-species extension makes the accepted adverse-family probability arbitrarily small under the release's filter. See the [paper](docs/paper.pdf) for the construction, the adverse-family limits and the known positive region. A complete classification by rates and tree remains open.

Run `python3 checks/verify.py` to reproduce all 2,700 ranked-history counts, 1,150 restrictions and sample exact rational certificates for both score bounds. The checker is independent of Lean and enumerates ranked trees directly.

The [Lean draft](lean/) pins the toolchain and Mathlib. It contains nine unfinished declarations, covering exact formulas and transfers from the stated branching-process premises. The [standalone Palomar archive](submission.zip) contains the pinned sources, paper and checks. Lean and Comparator compilation are deferred. [Manifest](MANIFEST.sha256).

Erin K. Molloy and Tandy Warnow posed the question. The-Anh Vu-Le directed the work. OpenAI Codex wrote the new derivation, paper, checker and Lean draft. The prior answer to `fastmulrfs.1` is credited for the candidate comparison and ranked counts.
