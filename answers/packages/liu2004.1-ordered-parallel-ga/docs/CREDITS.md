# Credits and Lean proof scope

Li-fang Liu, Hong-wei Huo and Bao-shu Wang developed MSAbyGA and posed the question. Anbarasu, Narayanasamy and Sundararajan, and Nguyen, Yoshihara, Yamamori and Yasunaga developed earlier parallel genetic aligners. The-Anh Vu-Le directed this work. OpenAI Codex assisted with the mathematical argument, implementation, tests, paper and Lean statements.

Lean verifies the finite scheduling and replay results in `lean/OrderedParallelGA/Proof.lean`. The matrix scorer and process execution are evaluated through the reference implementation.

| Lean declaration | Paper |
| --- | --- |
| `first_fresh_characterization` | Theorem 1, explicit accepted list and stopping index |
| `batch_replay` | Theorem 1, preservation across contiguous blocks |
| `batch_overhead` | Theorem 1, at most $B-1$ speculative attempts |
| `batch_overhead_tight` | Theorem 1, a full block showing the bound is attained |
| `trajectory_congr` | Theorem 2, induction over equal generation transitions |
| `block_worker_load` | Theorem 3, finite integer cost form of the bound |
| `splice_preserves_ungapped_row` | Matrix operators, the row-wise splice used at shared cuts |
