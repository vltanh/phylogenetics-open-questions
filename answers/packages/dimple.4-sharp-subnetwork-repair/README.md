# Sharp correction bounds for selected rooted subnetworks

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Sources](RESEARCH_NOTE.md) · [Checks](VERIFICATION.md)

The [DIMPLE merger question](../../../questions/dimple.4.json) concerns erroneous subnetwork relationships. The [exact merger](code/merger.py) keeps matching observations that witness every reticulation. It chooses the greatest retained weight and then the highest supplied score across all maximizing sets. It revises disagreements and imputes erased records by restricting the chosen topology. At unit weights, this refines the conditional score rule of [DIMPLE Definition 4](https://doi.org/10.64898/2026.10.12.758494).

For a fixed guide, unit costs and mutable event evidence, uniform repair of $t$ wrong records and $e$ known erasures is possible under the provenance constraint exactly when every pair of candidates differs on more than $2t+e$ records and every reticulation is witnessed on more than $t+e$ records. Indivisible weights give an exact subset partition test. The paper treats forced observations and joint event assignments as well.

## Run the exact merger

Use Python 3.10 or later from this directory. The example supplies rooted triple names and an erasure. The candidate with the higher score loses on retention.

```sh
PYTHONPATH=code python3 -B - <<'PY'
from merger import Candidate, first_failure, merge

a = Candidate("A", ("ab|c",) * 4, score=1)
b = Candidate("B", ("ac|b",) * 4, score=9)
observed = ("ab|c", None, "ac|b", "ab|c")
winner, = merge((a, b), observed)
assert winner.candidate == a
assert winner.changed == {2} and winner.erased == {1}
assert winner.repaired == a.records
assert first_failure((a, b), erased={1}).cost == 2
PY
```

The catalogue supplies admissible topologies of a single guide, their canonical restrictions, distinct event identities and the positions witnessing each event on agreement. Use `events=(("r", {0, 2}),)` for a reticulation witnessed by either listed position. Repeated identifiers in a candidate are rejected. An optional upward closed `joint(candidate, kept)` tests simultaneous evidence. Supply attained rational scores for exact comparisons. The program accepts finite catalogues and scores as input. The complete binary enumeration bound and the likelihood attainment condition are in the paper.

`merge` returns all tied revisions and returns an empty tuple on infeasibility. `first_failure` gives the first adverse weighted budget, or `None` if every budget is safe. Its witness forms a mixed profile directly for collisions. Provenance attacks use a caller-supplied legal alternative at each changed index. See the [enumeration checks](checks/mergers.py).

## Vote on rooted galls

The [local decoder](code/subnetwork_repair.py) projects canonical rooted records to trinets, votes by weight and reconstructs a simple gall. It supports an unknown hybrid, a specified hybrid or an `allowed` set of possible hybrids, repeated positions, erasures and exact rational votes. The [graph checks](checks/dags.py) compare its output with direct path restrictions and the exact merger. Published full-deck reconstructors extend the topology guarantee to recoverable binary level-at-most-two networks and binary orchard networks. The provenance test in those classes depends on the event rule.

## Verification

```sh
python3 -B checks/verify.py
python3 -B checks/mergers.py
python3 -B checks/dags.py
python3 -B checks/build_archive.py --check
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 -B scripts/sync_targets.py --check
python3 -B scripts/update_metadata.py --check
```

The metadata check uses PyYAML. The [Challenge](lean/palomar/SubnetworkRepair/Challenge.lean), [Solution](lean/palomar/SubnetworkRepair/Solution.lean), [Comparator configuration](lean/palomar/SubnetworkRepair/comparator.json) and [formalization metadata](lean/palomar/SubnetworkRepair/formalization.yaml) accompany the [source archive](palomar-source.zip) and [checksum](palomar-source.sha256).

Ziyun Guang, Nicolae Sapoval, Zhi Yan, Mark Kessler and Luay Nakhleh posed the question. The-Anh Vu-Le directed the work. OpenAI Codex assisted with the mathematics, exposition, Lean and executable checks.
