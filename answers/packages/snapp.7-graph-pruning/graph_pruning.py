"""Diffusion sample likelihoods by ancestry-graph simulation and exact forest pruning."""

from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, count, product
from math import isfinite
from pathlib import Path
from random import Random
import json


@dataclass(frozen=True)
class Gate:
    child: int
    parents: tuple
    rule: str


@dataclass(frozen=True)
class Graph:
    vertices: int
    samples: tuple
    roots: dict
    gates: tuple

    def __post_init__(self):
        vertices = set(range(self.vertices))
        if self.vertices < 0 or not set(self.samples) <= vertices or len(set(self.samples)) != len(self.samples):
            raise ValueError("Use distinct sample vertices in range.")
        assigned = set(self.roots)
        if any(not 0 <= p <= 1 for p in self.roots.values()):
            raise ValueError("Invalid root frequency.")
        for gate in self.gates:
            expected = {"copy": 1, "and": 2, "or": 2}.get(gate.rule)
            if gate.child in assigned or not expected or len(gate.parents) != expected:
                raise ValueError("Invalid or duplicate gate.")
            if len(set(gate.parents)) != expected or any(
                    p <= gate.child or p >= self.vertices for p in gate.parents):
                raise ValueError("Parents must be distinct and older than the child.")
            assigned.add(gate.child)
        if assigned != vertices:
            raise ValueError("Every vertex must have a gate or root probability.")

    def exact(self):
        """Use the supplied binary floating-point root values as exact rationals."""
        return Graph(self.vertices, self.samples, {i: Fraction(p) for i, p in self.roots.items()},
                     self.gates)

    def detached(self):
        return tuple(sorted({gate.parents[1] for gate in self.gates if len(gate.parents) == 2}))

    def probability(self, observations):
        """Exact sum-product over a forest for each detached-parent assignment."""
        if len(observations) != len(self.samples) or any(bit not in (0, 1) for bit in observations):
            raise ValueError("Give a labeled binary pattern on all sampled chromosomes")
        evidence = dict(zip(self.samples, observations))
        detached = self.detached()
        total = 0
        for assignment in product((0, 1), repeat=len(detached)):
            fixed = dict(zip(detached, assignment))
            if any(vertex in evidence and evidence[vertex] != bit for vertex, bit in fixed.items()):
                continue
            messages = [[1, 1] for _ in range(self.vertices)]
            for vertex, bit in (evidence | fixed).items():
                messages[vertex][1 - bit] = 0
            parent_of = {}
            for gate in self.gates:
                ancestor = gate.parents[0]
                if gate.rule == "copy":
                    choices = (0, 1)
                else:
                    other = fixed[gate.parents[1]]
                    choices = (other, 1) if gate.rule == "or" else (0, other)
                parent_of[gate.child] = ancestor, choices
            forest_sum = 1
            for vertex, message in enumerate(messages):
                if vertex in parent_of:
                    parent, choices = parent_of[vertex]
                    messages[parent][0] *= message[choices[0]]
                    messages[parent][1] *= message[choices[1]]
                else:
                    prior = self.roots[vertex]
                    forest_sum *= (1 - prior) * message[0] + prior * message[1]
            total += forest_sum
        return total

    def sample_pattern(self, rng):
        """Independent root types and deterministic forward genotype gates."""
        types = {vertex: int(rng.random() < float(p)) for vertex, p in self.roots.items()}
        for gate in sorted(self.gates, key=lambda gate: gate.child, reverse=True):
            values = tuple(types[parent] for parent in gate.parents)
            types[gate.child] = (values[0] if gate.rule == "copy"
                                 else max(values) if gate.rule == "or" else min(values))
        return tuple(types[vertex] for vertex in self.samples)


def nonnegative(x):
    value = float(x)
    if not isfinite(value) or value < 0:
        raise ValueError("Expected a finite nonnegative rate")
    return value


def probabilities(weights):
    if not weights or any(nonnegative(value) > 1 for value in weights.values()):
        raise ValueError("Expected some probability mass on valid parent populations")
    if abs(sum(weights.values()) - 1) > 1e-10:
        raise ValueError("Population mixing probabilities must sum to one")
    return weights


def validate(model):
    samples = model["samples"]
    epochs = model["epochs"]
    if not samples or not epochs or any(type(n) is not int or n < 1 for n in samples.values()):
        raise ValueError("Give positive integer sample counts and at least one epoch")
    active = set(epochs[0]["drift"])
    if not set(samples) <= active:
        raise ValueError("Every sample population must be active in the first epoch")
    for j, epoch in enumerate(epochs):
        if set(epoch["drift"]) != active:
            raise ValueError("Epoch populations must agree with the preceding pulse map")
        nonnegative(epoch["duration"])
        for rate in epoch["drift"].values():
            nonnegative(rate)
        for population, rates in epoch.get("mutation", {}).items():
            if population not in active or len(rates) != 2:
                raise ValueError("Use a pair of mutation rates for each specified active population")
            for rate in rates:
                nonnegative(rate)
        for population, rate in epoch.get("selection", {}).items():
            if population not in active or not isfinite(rate):
                raise ValueError("Use finite selection coefficients in active populations")
        moves = set()
        for source, target, rate in epoch.get("migration", []):
            if source == target or not {source, target} <= active or (source, target) in moves:
                raise ValueError("Use distinct active populations and one rate per migration direction")
            nonnegative(rate)
            moves.add((source, target))
        pulse = epoch.get("pulse", {})
        if not set(pulse) <= active:
            raise ValueError("A pulse starts in a population that was inactive")
        if j + 1 == len(epochs):
            older = model["root"]
        else:
            older = epochs[j + 1]["drift"]
        reachable = set(active) - set(pulse)
        for weights in pulse.values():
            reachable.update(probabilities(weights))
        if not reachable <= set(older):
            raise ValueError("The pulse must map every active population to a defined older population")
        active = set(older)
    for rate in model["root"].values():
        if nonnegative(rate) > 1:
            raise ValueError("Root frequencies must be between zero and one")
    return model


def weighted_choice(rng, weighted):
    total = sum(weight for weight, _ in weighted)
    roll = rng.random() * total
    for weight, value in weighted:
        roll -= weight
        if roll < 0:
            return value
    return weighted[-1][1]


def sample_graph(model, rng):
    live = {index: population
            for index, population in enumerate(pop for pop, count in model["samples"].items()
                                                for _ in range(count))}
    samples = tuple(live)
    roots, gates = {}, []
    counter = len(live)

    def new_vertex(population):
        nonlocal counter
        vertex = counter
        counter += 1
        live[vertex] = population
        return vertex

    for epoch in model["epochs"]:
        elapsed = 0.0
        duration = epoch["duration"]
        while live and elapsed < duration:
            events = []
            for a, b in combinations(live, 2):
                if live[a] == live[b]:
                    rate = epoch["drift"][live[a]]
                    if rate:
                        events.append((rate, ("coalescence", a, b)))
            for a, population in live.items():
                mutation = epoch.get("mutation", {}).get(population, (0, 0))
                if sum(mutation):
                    events.append((sum(mutation), ("reset", a, mutation[0] / sum(mutation))))
                selected = epoch.get("selection", {}).get(population, 0)
                if selected:
                    events.append((abs(selected), ("selection", a, "or" if selected > 0 else "and")))
                events.extend((rate, ("migration", a, target))
                              for source, target, rate in epoch.get("migration", ())
                              if source == population and rate)
            total = sum(rate for rate, _ in events)
            if not isfinite(total):
                raise ValueError("Event intensities overflowed")
            if not total:
                break
            elapsed += rng.expovariate(total)
            if elapsed >= duration:
                break
            kind, a, other = weighted_choice(rng, events)
            population = live.pop(a)
            if kind == "coalescence":
                live.pop(other)
                parent = new_vertex(population)
                gates.extend((Gate(a, (parent,), "copy"), Gate(other, (parent,), "copy")))
            elif kind == "reset":
                roots[a] = other
            elif kind == "selection":
                parents = (new_vertex(population), new_vertex(population))
                gates.append(Gate(a, parents, other))
            else:
                live[a] = other
        for a, population in live.items():
            if population in epoch.get("pulse", {}):
                destinations = epoch["pulse"][population]
                live[a] = weighted_choice(rng, [(p, target) for target, p in destinations.items() if p])
    roots.update({a: model["root"][population] for a, population in live.items()})
    return Graph(counter, samples, roots, tuple(gates))


def estimate_site(model, observations, rng, polymorphic=False, max_attempts=10000):
    if polymorphic and len(set(observations)) < 2:
        raise ValueError("A polymorphism-conditioned pattern must contain both alleles")
    attempts = count(1) if max_attempts is None else range(1, max_attempts + 1)
    for attempt in attempts:
        graph = sample_graph(model, rng)
        if not polymorphic:
            return graph.probability(observations), attempt
        n = len(observations)
        graph = graph.exact()
        kept = 1 - graph.probability((0,) * n) - graph.probability((1,) * n)
        if rng.randrange(kept.denominator) < kept.numerator:
            return float(graph.probability(observations) / kept), attempt
    raise RuntimeError("No polymorphic graph was accepted within the attempt budget")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("configuration", type=Path)
    parser.add_argument("--seed", type=int, required=True)
    parser.add_argument("--graphs", type=int, default=1000)
    parser.add_argument("--polymorphic", action="store_true")
    parser.add_argument("--max-attempts", type=int, default=10000,
                        help="proposal budget per draw, or zero to run without a cap")
    args = parser.parse_args()
    try:
        data = json.loads(args.configuration.read_text())
        model = validate(data["model"])
        observed = data["observed"]
        if len(observed) != sum(model["samples"].values()) or any(bit not in (0, 1) for bit in observed):
            raise ValueError("Provide a labeled binary pattern in the configured population order")
        if args.graphs < 1:
            raise ValueError("Give a positive graph count")
        if args.max_attempts < 0:
            raise ValueError("The graph proposal budget must be nonnegative")
        if args.polymorphic:
            from counts import evidence
            evidence(model, observed, True)
        rng = Random(args.seed)
        results = [estimate_site(model, observed, rng, args.polymorphic, args.max_attempts or None)
                   for _ in range(args.graphs)]
    except (OSError, ValueError, RuntimeError, TypeError, KeyError) as exc:
        parser.error(str(exc))
    chance = sum(score for score, _ in results) / len(results)
    variance = sum((score - chance) ** 2 for score, _ in results) / max(1, len(results) - 1)
    print(json.dumps({"labeled_site_probability_estimate": chance,
                      "monte_carlo_standard_error": (variance / len(results)) ** 0.5,
                      "ancestry_graph_proposals": sum(attempts for _, attempts in results),
                      "graphs": len(results)}, indent=2))


if __name__ == "__main__":
    main()
