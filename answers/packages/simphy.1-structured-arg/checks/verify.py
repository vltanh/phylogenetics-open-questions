"""Check bounded migration/recombination proposals against small CTMCs and native output."""

from math import exp, expm1, sqrt
from pathlib import Path
from random import Random
import csv
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from structured_arg import Demography, sample_conditional, sample_path
from simphy_schedule import convert, locus_tree


def fixture(sites, samples, until, coal, recombination=0.0, migration=(), bounded=()):
    return Demography.load({
        "positions": sites,
        "samples": samples,
        "epochs": [
            {
                "until": until, "coal": coal,
                "crossovers": [recombination] * (sites - 1),
                "migration": migration, "bounded": bounded,
                "merge": dict.fromkeys(coal, "ancestral"),
            },
            {"until": None, "coal": {"ancestral": 1.0}},
        ],
    })


def by_uniformization(jumps, final, time):
    rate = max(sum(row.values()) for row in jumps)
    vector = [1.0] + [0.0] * (len(jumps) - 1)
    weight = exp(-rate * time)
    acceptance = 0.0
    for count in range(150):
        acceptance += weight * sum(vector[i] for i in final)
        updated = [0.0] * len(jumps)
        for source, row in enumerate(jumps):
            updated[source] += vector[source] * (1 - sum(row.values()) / rate)
            for target, jump in row.items():
                updated[target] += vector[source] * jump / rate
        vector = updated
        weight *= rate * time / (count + 1)
    assert weight < 1e-100
    return acceptance


def check_acceptance(name, model, expected, rng, replicates=12000):
    accepted = sum(sample_path(model, rng, trace=False) is not None for _ in range(replicates))
    actual = accepted / replicates
    allowance = 5 * sqrt(expected * (1 - expected) / replicates) + 2 / replicates
    assert abs(actual - expected) < allowance, (name, actual, expected)
    return {"trials": replicates, "accepted": accepted, "expected": expected}


def audit_genealogies(result):
    count = len(result["samples"])
    for root, edges in zip(result["site_roots"], result["site_edges"]):
        outgoing = {}
        parents = {}
        for parent, child in edges:
            assert child not in parents
            parents[child] = parent
            assert result["genealogy_nodes"][parent]["time"] > result["genealogy_nodes"][child]["time"]
            outgoing.setdefault(parent, []).append(child)
        assert len(edges) == 2 * (count - 1)
        assert root not in parents
        reached = set()
        stack = [root]
        while stack:
            vertex = stack.pop()
            if vertex < count:
                reached.add(vertex)
            else:
                assert len(outgoing[vertex]) == 2
                stack.extend(outgoing[vertex])
        assert reached == set(range(count))


def audit_carriers(result):
    alive = {
        index: (carrier["population"], set(carrier["sites"]))
        for index, carrier in enumerate(result["initial_carriers"])
    }
    for event in result["events"]:
        parents = [alive.pop(index) for index in event["from_carriers"]]
        children = event["to_carriers"]
        for child in children:
            assert child["id"] not in alive
            alive[child["id"]] = child["population"], set(child["sites"])
        from_sites = set.union(*(sites for _, sites in parents))
        to_sites = set.union(*(set(child["sites"]) for child in children))
        assert from_sites == to_sites
        if event["kind"] == "recombination":
            assert len(children) == 2
            assert max(children[0]["sites"]) < event["boundary"] <= min(children[1]["sites"])


def main():
    rng = Random(30199)
    time = 0.75
    c = 1.3
    r = 0.7
    m = 0.38
    tests = {}
    ordinary = fixture(1, {"x": "A", "y": "A"}, time, {"A": c}, bounded=("A",))
    expected = -expm1(-c * time)
    tests["one_site_bounded"] = check_acceptance("ordinary", ordinary, expected, rng)
    recombination = fixture(2, {"x": "A"}, time, {"A": c}, r, bounded=("A",))
    expected = (c + r * exp(-(c + r) * time)) / (c + r)
    tests["disjoint_recombination_coalescence"] = check_acceptance("recombining", recombination, expected, rng)
    switches = (("A", "B", m), ("B", "A", m))
    migration = fixture(1, {"x": "A", "y": "B"}, time, {"A": c, "B": c},
                        migration=switches, bounded=("A", "B"))
    # Both occupied populations pass at the boundary. Two occupants in either one fail.
    expected = by_uniformization(({1: 2 * m}, {0: 2 * m, 2: c}, {}), (0, 2), time)
    tests["migration_bounded"] = check_acceptance("migration", migration, expected, rng)
    combined = fixture(2, {"x": "A"}, time, {"A": c, "B": c}, r, switches, ("A", "B"))
    jumps = ({1: m, 2: r}, {0: m, 4: r}, {0: c, 3: 2 * m},
             {2: m, 4: m}, {1: c, 3: 2 * m})
    expected = by_uniformization(jumps, (0, 1, 3), time)
    tests["combined_migration_and_recombination"] = check_acceptance("combined", combined, expected, rng)
    impossible = fixture(1, {"x": "A", "y": "A"}, time, {"A": 0}, bounded=("A",))
    try:
        sample_conditional(impossible, rng, max_attempts=3)
    except RuntimeError:
        pass
    else:
        raise AssertionError("An impossible conditioning event was silently accepted")

    unrepresentable = Demography.load({
        "positions": 1,
        "samples": {"x": "A", "y": "A"},
        "epochs": [{"until": None, "coal": {"A": 1e-320}}],
    })
    try:
        sample_path(unrepresentable, Random(0), trace=False)
    except ValueError as error:
        assert "floating-point resolution" in str(error)
    else:
        raise AssertionError("An unrepresentable event time was accepted")

    tree = locus_tree((ROOT / "examples/native-locus.trees").read_text())
    bounded = next(csv.reader([(ROOT / "examples/native-daughters.out").read_text().strip()], quotechar="'"))
    contacts = (("A_0", "B_0", 0, 6, 0.03), ("B_0", "A_0", 0, 6, 0.03))
    data = convert(tree, bounded, 5, 2, 1 / 3, 0.015, contacts)
    assert data == json.loads((ROOT / "examples/demography.json").read_text())
    model = Demography.load(data)
    expected_bounds = {name for epoch in model.epochs for name in epoch.bounded}
    assert expected_bounds == set(bounded) == {"A_2", "3"}
    kinds, different, max_attempts = set(), 0, 0
    for seed in range(64):
        ancestry = sample_conditional(model, Random(seed))
        audit_genealogies(ancestry)
        audit_carriers(ancestry)
        kinds.update(event["kind"] for event in ancestry["events"])
        different += len({tuple(edges) for edges in ancestry["site_edges"]}) > 1
        max_attempts = max(max_attempts, ancestry["attempts"])
    assert {"migration", "recombination", "coalescence", "population_merge"} <= kinds
    assert different > 0
    reference = convert(tree, bounded, 5, 2, 1 / 3, 0)
    baseline = sample_conditional(Demography.load(reference), Random(28))
    assert all(edges == baseline["site_edges"][0] for edges in baseline["site_edges"])
    print(json.dumps({"acceptance_checks": tests, "native_locus_daughter_bounds": sorted(bounded),
                      "native_export_conditioned_draws": 64, "native_marginal_genealogies_audited": 320,
                      "native_draws_with_distinct_genealogies": different,
                      "native_peak_attempt_count": max_attempts, "native_event_types": sorted(kinds)},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
