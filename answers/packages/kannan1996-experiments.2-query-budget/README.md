# Further triplet experiments after partial observations

This package addresses `kannan1996-experiments.2`, the additional-experiment question in §8, p. 49 of Kannan, Lawler and Warnow's 1996 paper. For a compatible transcript of resolved experiments, the root split takes exactly \(c-2\) more adaptive queries, where \(c\) is the number of connected components of the Aho graph on the full taxon set.

For full reconstruction, the exact deterministic minimax budget is the sum of the local budgets at the vertices of the strict consensus of all consistent trees. Each local problem is on the child clades of a vertex. The draft gives an exact fixed-parameter algorithm in the consensus's maximum outdegree and a polynomial-time root-first strategy with a per-tree guarantee. An efficient exact minimax procedure without a bound on the maximum outdegree remains open. [Draft PDF](docs/paper.pdf) · [TeX](docs/paper.tex)

Run `python3 checks/verify.py` to enumerate every compatible transcript on four taxa and independently check 158 seeded transcripts on five taxa. The checker compares the exact decision-tree optimum on the whole trees to the computed root cost and factor sum. It also runs the root-first strategy on every compatible tree in the screen.

The [Lean project](lean/) states the graph and strategy results using leaf-set hierarchies, finite legal query branches and per-candidate query budgets. `Main.lean`, `Challenge.lean` and `Solution.lean` each contain nine unfinished theorem declarations. The local recurrence and state bound are stated in Lean, while the implementation-level time bound is in the draft proof. Lean and Comparator compilation are deferred. The [standalone Palomar archive](submission.zip) includes the pinned sources, checks and paper. [File manifest](MANIFEST.sha256)

Sampath K. Kannan, Eugene L. Lawler and Tandy J. Warnow posed the question. The-Anh Vu-Le directed the work. OpenAI Codex developed the results, wrote the draft and checker, and prepared the unfinished Lean statements. BUILD, the polynomial strict-consensus method, the known-target criterion and the general decision-tree direct sum principle are credited in the draft.
