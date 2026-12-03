# Polynomial-time component bounds for perfectly compatible characters

This draft answers `goldberg1996-phylogenetic-number.5` with a deterministic polynomial-time guarantee. For every fixed rational $\epsilon>0$, an input admitting a perfect phylogeny has an efficiently constructible tree with at most $\lfloor(2+\epsilon)(r-1)\rfloor$ components per state when $r\ge2$. The constant-state case is exact. The [paper](docs/paper.pdf) also gives state-specific bounds for arbitrary inputs. The optimal guarantee remains open.

Run `python3 checks/verify.py` for exact checks of terminal shortcutting and the graphic rounding example. The checker does not solve the full feasibility or perfect-phylogeny subroutines.

The [Lean project](lean/) pins Lean and Mathlib. Seven draft statements have unfinished proofs. The [standalone archive](submission.zip) has the Palomar source, manuscript and exact checks. Lean and Comparator compilation are deferred. [Checksums](MANIFEST.sha256).

Leslie Ann Goldberg, Paul W. Goldberg, Cynthia A. Phillips, Elizabeth Sweedyk and Tandy Warnow posed the question. The-Anh Vu-Le directed this work. OpenAI Codex derived the new bounds and wrote the manuscript, checker and Lean draft. The paper credits the prior algorithms and rounding theorem at their use.
