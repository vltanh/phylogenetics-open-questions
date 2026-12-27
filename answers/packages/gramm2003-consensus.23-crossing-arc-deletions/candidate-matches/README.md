# Arc-preserving alignment by packing and charging viable matches

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Solver](checks/solver.py) · [Solution](lean/palomar/ArcChoices/Solution.lean)

For normalized deletion budget K and target length L, let d be the minimum number of viable pairs left unassigned when charging pairs to distinct incident positions. Two-sided arc-preserving alignment takes O*(2.3146^((K+d)/2)) time even with shared arc endpoints. A packing into b singleton or conflicting-pair blocks gives exponent b−L. If each viable component has a side of maximum degree two, this exponent is at most K after a capacity check.

[Gramm’s question](../../../../questions/gramm2003-consensus.23.json) concerns matchings. [Theorem 7 of the matching paper](../docs/paper.pdf) gives fixed-parameter tractability in deletions alone for those inputs. The algorithms here permit arcs sharing an endpoint. Their exponential bounds depend on the viable pairs, which can be computed from the words alone.

A pair is viable when it belongs to a sufficiently long ordinary common subsequence. The viable graph has positions as vertices and viable pairs as edges. Its components contribute `max(0, edges − vertices)` to `d`. In particular a pseudoforest has `d = 0`. The conflict graph instead has the pairs as vertices and forbids sharing a position, reversing order or disagreeing on an arc.

## Lean correspondence

Lean proves the independent-set and vertex-cover equivalences, the clause count and threshold equivalence, the packing from component choices, the numerical unary bound and the endpoint and block inequalities for every feasible half-integral assignment. The prefix and suffix algorithm, the matching constructions, existence of a half-integral optimum, software correspondence and the cited parameterized runtimes are paper arguments.

`Half` represents unit and half entries by disjoint sets of cells. `Charge` restricts the endpoint assignment to the complement of the unassigned cells. In `violations` each conflict is counted in increasing index order.

| Declaration | Manuscript |
|---|---|
| `viable_independent` | Section 1, ordinary viability and independent sets |
| `block_deficit` | Theorem 1, exact deficit for conflict-free assignments |
| `clause_reduction` | Theorem 1, equivalence at the clause threshold |
| `component_budget` | Corollary 2, component size inequality |
| `component_choice_packing` | Corollary 2, partition into disjoint stars |
| `unary_deficit` | Section 2, arithmetic lower bound for the unary example |
| `cover_decision` | Theorem 3, deletion feasibility and integral cover size |
| `relaxation` | Theorem 3, fractional rejection criterion |
| `packing_bound` | Theorem 3, fractional weight per packing |
| `charge_bound` | Theorem 3, endpoint charge inequality |
| `charge_exponent` | Theorem 3, excess over the target |

## Verification

```sh
python3 -B checks/verify.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The [comparison configuration](lean/palomar/ArcChoices/comparator.json) relates the independent Challenge statements to the Solution. The library and Solution are the subjects of the axiom audit.

The reference search uses zero-based positions with increasing arc endpoints. `instance` returns the viable pairs, conflicts and target length when the ordinary LCS test passes. `formula` exports the clause multiset and threshold. `certificates` returns the endpoint assignment, twice the fractional optimum and twice its excess over the target. `solve` uses fractional rejection and exact branch and bound. The time bounds use the algorithms of [Lokshtanov et al., Theorem 2 and Corollary 2](https://arxiv.org/pdf/1203.0833#page=27).

The verifier compares witnesses to induced subwords. On small instances it checks the threshold against assignments to the exported clauses, the endpoint deficit against subset deficiencies, and the fractional optimum against enumeration of the possible unit entries.
