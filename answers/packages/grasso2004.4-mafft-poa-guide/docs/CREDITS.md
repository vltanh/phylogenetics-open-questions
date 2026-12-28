# Credits and theorem map

Catherine Grasso and Christopher Lee posed the hybrid design and developed Progressive POA. Kazutaka Katoh and collaborators developed MAFFT. Katoh and Hiroyuki Toh developed PartTree. The-Anh Vu-Le directed the research.

| Lean declaration | Scope in Theorem 1 |
| --- | --- |
| `pair_count` | A binary guide with disjoint child leaf sets emits one fewer score row than leaves. |
| `postorder_replay` | The postorder pairs produce the exact clade trace and terminal component. |
| `ranked_replay` | Descending integer score order preserves replay with arbitrary nonpositive rows on the same leaves. |
| `pair_lower_bound` | A pair list that consolidates the initial singleton components has length at least the leaf count minus one. |

The declarations concern finite tree and component operations. The pinned C binary, parsing, complexity and experimental results are checked outside Lean.
