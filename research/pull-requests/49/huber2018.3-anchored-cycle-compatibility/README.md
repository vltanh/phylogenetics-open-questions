# Missing anchored four-cycles: compatibility and closure

**Question:** `huber2018.3` — closure and inference for missing-data quarnets.

Every supplied quarnet here is an **undirected four-cycle containing one common
anchor taxon**. The package establishes:

1. **A single-cycle normal form.** Any binary level-1 network can be replaced
   by one cycle on the same taxa that preserves all displayed input quarnets.
2. **Exact weighted Maximum Betweenness equivalence.** This includes optimum
   values and score-preserving conversions. Decision compatibility is
   NP-complete even when each four-taxon support has at most one input quarnet.
3. **A concrete closure obstruction.** Seven quarnets on eight taxa are thin,
   consistent, and closed under all three published rules, yet incompatible.
   Exactly five can be retained; an explicit maximizing network is supplied.
4. **An exact solver.** Subset dynamic programming takes
   `O((n+m) 2^n)` arithmetic operations and `O(2^n+n+m)` memory, with `n`
   non-anchor taxa and `m` constraints. This uses a standard ordering-CSP
   dynamic program after the new normal-form reduction.

## Deliverables

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean development](lean/AnchoredCycle/Main.lean).
- [Palomar Challenge](lean/palomar/AnchoredCycle/Challenge.lean),
  [Solution](lean/palomar/AnchoredCycle/Solution.lean),
  [configuration](lean/palomar/AnchoredCycle/comparator.json), and
  [metadata](lean/palomar/AnchoredCycle/formalization.yaml).
- [Exact solver](checks/solve.py), [Fano input](checks/fano.json),
  [explicit optimal network](checks/fano-solution.json), and
  [independent checks](checks/verify.py).
- [Triage and literature record](RESEARCH.md).

## Run the solver

```sh
python3 checks/solve.py checks/fano.json --output /tmp/fano-solution.json
python3 checks/verify.py
python3 lean/scripts/audit_sources.py
```

Input contains `taxa`, `anchor`, and `constraints`; each constraint has a
four-element cyclic `order` and optional nonnegative rational `weight`.
Rotation and reversal describe the same undirected cycle. Taxa not appearing
in constraints remain in the output. By default the solver rejects conflicting
orders on one support; `require_thin: false` allows weighted optimization of
such observations. Output includes exact weight, retained input indices,
circular order, and a graph certificate with degree-three internal vertices.

The Fano example returns weight **5 of 7**, with `compatible: false`. Its
closure is unchanged: the seven supports intersect pairwise in only two taxa,
while CL3 requires a three-taxon overlap; CL1 and CL2 require cut-edge qnets.

## Formal scope and status

**Reviewed Lean draft; no compilation or kernel verification was performed.**
The proof library and Solution contain no admissions. The independent
Challenge contains 14 intentional placeholders. Comparator and NanoDa remain
pending; no external registration or acceptance is claimed.

The formal model is a concrete recursive binary cactus with leaf, fork, and
ordered-cycle constructors. The proof derives frontier preservation from
its literal restriction cases. It does not assume a frontier oracle or a
normal-form conclusion. A full definition of CL1–CL3 is included.

The correspondence between recursive cactuses and raw graph restriction is
proved in the paper and independently tested; it is not separately formalized.
NP-completeness uses Opatrny's cited theorem plus the paper's thinness-preserving
reduction. Complexity classes and the Python dynamic program are outside Lean's
scope. Every numbered paper result has an explicit coverage row.

Exact checks passed:

| Check | Count |
| --- | ---: |
| Raw binary cactus graphs | 240 |
| Graph restrictions compared with recursive display | 15,120 |
| All Fano leaf orders | 5,040 |
| Independent Fano graph restrictions | 35,280 |
| Ordered five-tuples checked against literal CL3 | 6,720 |
| Weighted instances: dynamic program, branch-and-bound, exhaustive agreement | 100 |
| Prefix upper-bound checks | 300 |
| Output graph certificates | 102 |

The mathematical upper bound of five uses the first and last elements of an
order; it does not rely on the permutation enumeration.

## Limits

This concerns 2018 **undirected** quarnets and a common anchor. It does not
settle general missing-data quarnet reconstruction, arbitrary semidirected
orientations, or a complete rule system for sparse data. Under thinness, the
weighted equivalence is with the equally thin Betweenness class; no unrestricted
approximation-hardness constant is silently transferred. Nonnegative weights
are essential for the dominance argument.

## Credits

The-Anh Vu-Le directed this research. OpenAI Codex, using GPT-6 Astra Pro,
prepared the arguments, manuscript, Lean draft, and checks. No human proof
review or source-author endorsement is claimed. Apache-2.0 under the repository
[LICENSE](../LICENSE).
