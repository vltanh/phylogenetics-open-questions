# Lean draft

This package pins Lean `v4.37.0-rc1`, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and all transitive Lake dependencies.

| Declaration | Paper statement |
| --- | --- |
| `fixed_time_coverage` | Conditional confidence at one specified alignment prefix |
| `prefix_coverage` | Simultaneous coverage over prefixes, implying coverage at stopping times |
| `jc_conditional_likelihood` | The conditional Jukes–Cantor graft probability |
| `attachment_tangent_bound` | A certified attachment interval bound via concavity |
| `pendant_log_concave` | Concavity of the log pendant likelihood envelope |
| `certified_box_bound` | The upper likelihood for a full split-position and pendant-parameter box |

Each model parameter, true or hypothesized, induces a normalized finite query law conditional on the fixed reference. The finite prefix mass is the sum over its possible completions. A parameter type may include dummy entries outside an edge's domain only if their assigned law is already in that edge's family. The likelihood bound is explicit and generic, allowing an approximation that dominates the continuous profile. The branch-and-bound algorithm uses the upper profile and derivative bounds as documented in the paper.

There are six unfinished theorem bodies. Definitions contain no placeholders or added axioms. Lean and Comparator execution were deferred.
