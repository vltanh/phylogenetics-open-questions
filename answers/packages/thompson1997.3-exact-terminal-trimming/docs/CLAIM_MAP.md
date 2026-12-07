# Lean claim map

| Manuscript scope | Lean declaration | Hypotheses and conclusion |
| --- | --- | --- |
| Theorem 1, per-row retention | `TerminalTrim.row_limit_characterization` | The row pointer enumerates exactly the eligible prefix caps in right-boundary order. |
| Theorem 1, global optimum | `TerminalTrim.cut_is_optimal` | An admissible full interval initializes the pointer sweep. Its output maximizes gain, then retained width, then preference for the earlier left endpoint. |
| Theorem 1, positive ends | `TerminalTrim.optimal_cut_earns_each_charge` | Every removed nonempty end has strictly positive net gain. |
| Theorem 2, rank count | `TerminalTrim.upper_rank_count` | The indices below a weak upper-rank threshold are bounded in number by the threshold. |
| Theorem 2, complete null | `TerminalTrim.calibrated_global_null` | A permutation-invariant probability law on the vector of rational scores gives a probability bound at the integer rank threshold. |

Optimization concerns the supplied gains, occupancy and retention constraints. The Python implementation uses prefix arrays and exact rational arithmetic. Its synthetic checks cover the rational scoring convention, the directional marks and the optimization and calibration rules. The choice of reliable comparison alignments, biological accuracy and downstream effects are empirical.
