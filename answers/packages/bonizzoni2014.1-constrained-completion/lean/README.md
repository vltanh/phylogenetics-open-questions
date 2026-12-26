# Constrained consistent gain–loss completion

The library defines a finite rooted signed-event tree with observations at nodes. The draft targets identify its feasible matrices with laminar completions, formulate the irreversible reinsertion of unconflicted columns, and state the exact Horn and 2-SAT reductions.

The manuscript and proof of the reduction are at `docs/paper.pdf` in the standalone archive. The Lean modules use Lean 4.37.0-rc1 and the Mathlib manifest supplied here. All eight library proofs contain placeholders. The manuscript's analysis covers running time and Python reference code checks small concrete cases. Lean and Comparator execution are deferred.

The-Anh Vu-Le directed the work. OpenAI Codex developed the mathematics, the manuscript and the Lean draft. Paola Bonizzoni, Anna Paola Carrieri, Gianluca Della Vedova and Gabriella Trucco posed the source question.
