# Credits and proof scope

Christopher Lee posed the problem. Maretty, Sibbesen and Krogh developed Bayesembler. Ma, Zheng and Kingsford developed exact transcript quantification over splice graphs. The-Anh Vu-Le directed the draft. OpenAI Codex assisted with the derivation, exact checks and Lean statements.

| Declaration | Remaining formal proof |
| --- | --- |
| gap_baseline | Use the injective column lookup to replace one gap term per observed path vertex. |
| graph_integral | Decompose each finite walk at its first edge. |
| dag_bound | Strict increase rules out nonzero contributions from longer walks. |
| partition_recurrence | Split by the unique block containing the prescribed element. |
| pair_mass | Split by the unique block containing both prescribed elements. |
| feature_mass | Distribute the product of feature-free block sums over path assignments. |

The table records all six unfinished proofs. The source uses finite weighted sums for unnormalized likelihoods and posterior numerators. The paper gives the probability normalization, sampling and complexity arguments. Compilation and Comparator were deferred.
