# Credits and draft proof status

Catherine Grasso and Christopher Lee posed the hybrid design and developed Progressive POA. Kazutaka Katoh and collaborators developed MAFFT; Katoh and Hiroyuki Toh developed PartTree. The-Anh Vu-Le directed this draft and OpenAI Codex assisted with the reduction, implementation, benchmark and Lean statements.

| Declaration | Remaining formal proof |
| --- | --- |
| pair_count | Count forks using validity and disjoint child leaf sets. |
| postorder_replay | Induct through the two child subtrees while preserving untouched clusters. |
| ranked_replay | Sort the distinct positive ranks, then show every extra row has both endpoints in the sole terminal cluster. |
| pair_lower_bound | Each row reduces the number of components by at most one. |

Compilation and Comparator were deferred. Tool invocation, parsing, complexity and experimental behavior are outside the mathematical statement of guide encoding.
