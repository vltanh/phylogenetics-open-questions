"""Simulate a finite-site structured ancestral process with joint daughter bounds."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import combinations
from math import inf, isfinite
from pathlib import Path
from random import Random
import json


@dataclass(frozen=True)
class Epoch:
    until: float
    coal: dict
    migration: dict
    crossovers: tuple
    merge: dict
    bounded: tuple


@dataclass(frozen=True)
class Demography:
    positions: int
    samples: tuple
    epochs: tuple

    @classmethod
    def load(cls, data):
        sites = data["positions"]
        samples = data["samples"]
        if type(sites) is not int or sites < 1 or not isinstance(samples, dict) or not samples:
            raise ValueError("Specify a positive site count and at least one labeled sample")
        if not data["epochs"]:
            raise ValueError("At least one epoch is required")
        epochs = []
        previous = 0.0
        expected = None
        for index, spec in enumerate(data["epochs"]):
            final = index == len(data["epochs"]) - 1
            if final != (spec["until"] is None):
                raise ValueError("Only the final epoch must have an open end")
            until = inf if final else float(spec["until"])
            if not final and (not isfinite(until) or until <= previous):
                raise ValueError("Finite epoch boundaries must be positive and increasing")
            coal = {name: finite_rate(rate) for name, rate in spec["coal"].items()}
            if not coal or (expected is not None and set(coal) != expected):
                raise ValueError("Active populations must match the previous population merger")
            migration = {}
            for source, target, raw in spec.get("migration", []):
                if source not in coal or target not in coal or source == target:
                    raise ValueError("Migration must join two distinct active populations")
                destinations = migration.setdefault(source, {})
                if target in destinations:
                    raise ValueError("Duplicate migration rate")
                destinations[target] = finite_rate(raw)
            crossovers = tuple(finite_rate(rate) for rate in spec.get("crossovers", [0] * (sites - 1)))
            if len(crossovers) != sites - 1:
                raise ValueError("Give one crossover rate per gap between modeled sites")
            merge = dict(spec.get("merge", {}))
            bounded = tuple(spec.get("bounded", ()))
            if not set(merge) <= set(coal) or not set(bounded) <= set(merge):
                raise ValueError("Daughter bounds must apply to populations ending at this boundary")
            expected = {merge.get(name, name) for name in coal}
            if final and (len(coal) != 1 or min(coal.values()) <= 0 or merge or bounded or migration):
                raise ValueError("The open epoch must be one positive-rate ancestral population")
            epochs.append(Epoch(until, coal, migration, crossovers, merge, bounded))
            previous = until
        if not set(samples.values()) <= set(epochs[0].coal):
            raise ValueError("Sample populations must be active at time zero")
        return cls(sites, tuple(samples.items()), tuple(epochs))


def finite_rate(raw):
    result = float(raw)
    if not isfinite(result) or result < 0:
        raise ValueError("Rates must be finite and nonnegative")
    return result


@dataclass(frozen=True)
class Carrier:
    population: str
    nodes: tuple
    serial: int


def opportunities(carriers, epoch):
    by_population = {}
    for i, carrier in enumerate(carriers):
        by_population.setdefault(carrier.population, []).append(i)
        for target, rate in epoch.migration.get(carrier.population, {}).items():
            if rate:
                yield rate, ("migration", i, target)
        occupied = [j for j, node in enumerate(carrier.nodes) if node is not None]
        for cut in range(occupied[0] + 1, occupied[-1] + 1):
            rate = epoch.crossovers[cut - 1]
            if rate:
                yield rate, ("recombination", i, cut)
    for population, indices in by_population.items():
        if epoch.coal[population]:
            for i, j in combinations(indices, 2):
                yield epoch.coal[population], ("coalescence", i, j)


def all_sites_resolved(carriers, sites):
    return all(sum(carrier.nodes[j] is not None for carrier in carriers) == 1 for j in range(sites))


def sample_path(model, rng, trace=True):
    """One unconditioned proposal, abandoned at a failed bound."""
    samples = [name for name, _ in model.samples]
    genealogy = [{"time": 0.0, "sample": name} for name in samples]
    arcs = [[] for _ in range(model.positions)]
    carriers = [Carrier(population, (i,) * model.positions, i)
                for i, (_, population) in enumerate(model.samples)]
    initial = [{"population": carrier.population, "sites": list(range(model.positions))}
               for carrier in carriers]
    events = []
    next_carrier = len(carriers)
    now = 0.0

    def derived(population, nodes):
        nonlocal next_carrier
        carrier = Carrier(population, tuple(nodes), next_carrier)
        next_carrier += 1
        return carrier

    def record(kind, before, after, **details):
        if trace:
            events.append({
                "kind": kind, "time": now,
                "from_carriers": [carrier.serial for carrier in before],
                "to_carriers": [
                    {"id": carrier.serial, "population": carrier.population,
                     "sites": [i for i, vertex in enumerate(carrier.nodes) if vertex is not None]}
                    for carrier in after
                ],
                **details,
            })

    for epoch in model.epochs:
        while epoch.until < inf or not all_sites_resolved(carriers, model.positions):
            choices = tuple(opportunities(carriers, epoch))
            total = sum(rate for rate, _ in choices)
            if not isfinite(total):
                raise ValueError("The total event intensity overflowed")
            if not total:
                break
            time = now + rng.expovariate(total)
            if epoch.until < inf and time >= epoch.until:
                break
            if not isfinite(time) or time <= now:
                raise ValueError("The next event time is outside floating-point resolution")
            now = time
            roll = rng.random() * total
            for rate, event in choices:
                roll -= rate
                if roll < 0:
                    break
            kind, index, other = event
            first = carriers[index]
            if kind == "migration":
                result = derived(other, first.nodes)
                carriers[index] = result
                record(kind, (first,), (result,))
            elif kind == "recombination":
                left = derived(first.population, first.nodes[:other] + (None,) * (model.positions - other))
                right = derived(first.population, (None,) * other + first.nodes[other:])
                carriers[index] = left
                carriers.append(right)
                record(kind, (first,), (left, right), boundary=other)
            else:
                second = carriers[other]
                overlap = [j for j, pair in enumerate(zip(first.nodes, second.nodes))
                           if pair[0] is not None and pair[1] is not None]
                ancestor = len(genealogy)
                if overlap:
                    genealogy.append({"time": now})
                    for j in overlap:
                        arcs[j].append((ancestor, first.nodes[j]))
                        arcs[j].append((ancestor, second.nodes[j]))
                combined = []
                for j, (a, b) in enumerate(zip(first.nodes, second.nodes)):
                    combined.append((a if b is None else b) if a is None or b is None else ancestor)
                result = derived(first.population, combined)
                carriers[index] = result
                del carriers[other]
                record(kind, (first, second), (result,), overlapping_sites=overlap)
        if epoch.until == inf:
            break
        now = epoch.until
        if any(sum(carrier.population == bounded for carrier in carriers) > 1 for bounded in epoch.bounded):
            return None
        for index, carrier in enumerate(carriers):
            if carrier.population in epoch.merge:
                result = derived(epoch.merge[carrier.population], carrier.nodes)
                carriers[index] = result
                record("population_merge", (carrier,), (result,))
    assert all_sites_resolved(carriers, model.positions)
    roots = [next(carrier.nodes[j] for carrier in carriers if carrier.nodes[j] is not None)
             for j in range(model.positions)]
    return {"samples": samples, "genealogy_nodes": genealogy, "site_edges": arcs,
            "site_roots": roots, "initial_carriers": initial, "events": events}


def sample_conditional(model, rng, max_attempts=10000, trace=True):
    if type(max_attempts) is not int or max_attempts < 1:
        raise ValueError("Give a positive attempt limit")
    for attempt in range(1, max_attempts + 1):
        result = sample_path(model, rng, trace=trace)
        if result is not None:
            return {"attempts": attempt, **result}
    raise RuntimeError(f"No proposal met all daughter bounds within {max_attempts} attempts")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("demography", type=Path)
    parser.add_argument("--seed", type=int, required=True)
    parser.add_argument("--attempts", type=int, default=10000)
    parser.add_argument("--no-trace", action="store_true")
    args = parser.parse_args()
    try:
        model = Demography.load(json.loads(args.demography.read_text()))
        result = sample_conditional(model, Random(args.seed), args.attempts, not args.no_trace)
    except (ValueError, KeyError, RuntimeError, OSError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
