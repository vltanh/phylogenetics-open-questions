# Every quartet median refines the strict consensus

The profile is a nonempty list of complete unrooted binary trees on the same labelled taxa. Repeated trees contribute according to their multiplicities. Any binary weighted quartet consensus that maximizes agreement on four-sets preserves every split shared by all input trees. The strict consensus is therefore a scaffold for the entire optimal family.

For a shared split, attach the two sides of a candidate at locations supplied by proxy leaves from the opposite sides. Averaging the repaired scores over all proxy pairs preserves the old same-side and three-to-one contributions. It adds one point per input for each previously missed two-to-two quartet. The strict increase forces every optimum to display the shared split. The strict-consensus vertices then give independent local refinement problems. Each unresolved four-set belongs to one vertex, and the weights of its incident branch patterns count all corresponding leaf choices. The exact score and count of optimal labelled trees follow by summing the local optima and multiplying their multiplicities. [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex)

The largest strict-consensus degree controls the running time even when many four-sets tie at maximum support. Each local problem uses unrestricted quartet optimization via a tripartition dynamic program. The published alternatives parameterize quartet choices or restrict the permitted split family. An individual unanimous quartet can be absent from every optimum. [Published scopes](../lafond2019.5-published-quartet-dp/README.md) · [Original question, §7](https://doi.org/10.1016/j.tcs.2018.10.005)

## Reference solver

Pass one JSON array of binary trees on standard input. Every tree has the same leaves numbered consecutively from zero, with at least four taxa. Each pair groups two children. The outermost pair marks a presentation root on an arbitrary edge.

```sh
printf '%s\n' '[[[0,1],[2,3]],[[0,2],[1,3]]]' | python -B checks/solver.py
python -B checks/check.py
python -B checks/projection_check.py
```

The output gives one optimal tree, its quartet agreement score, the number of distinct optimal labelled trees and the maximum strict-consensus degree. The checks compare against unrestricted tree enumeration, verify the proxy score average by graph pruning and gluing, and exercise a degree-four family with exponentially many optima.

## Lean scope

The Lean results cover the exact proxy-score averaging arithmetic and its optimality implication, the score sum given the centered-quartet partition, independent maximizer counts, and the exact maximum-score subset recurrence. The two-anchor score identity takes the per-quartet branch multiplicities as hypotheses. The geometric score hypotheses, the local-to-global tree bijection and the resource bounds are established in the manuscript. [Claim map](CLAIM_MAP.md) · [Standalone source package](palomar-source.zip)

The-Anh Vu-Le directed the research. OpenAI Codex developed the split projection, decomposition, executable solver and Lean proofs. Lafond and Scornavacca posed the structural question, and the cited authors developed the earlier quartet dynamic programs.
