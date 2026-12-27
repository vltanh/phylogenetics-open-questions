"""Construct a rooted unordered binary-character network with certified bounds."""
from __future__ import annotations

import argparse
from dataclasses import dataclass, field
import json


def is_subset(a: int, b: int) -> bool:
    return a & b == a


def conflict(a: int, b: int) -> bool:
    overlap = a & b
    return overlap not in (0, a, b)


def longest_chain(profiles: set[int]) -> list[int]:
    rows = sorted(profiles, key=lambda bits: (bits.bit_count(), bits))
    length = [1] * len(rows)
    predecessor = [-1] * len(rows)
    for i, current in enumerate(rows):
        for j, previous in enumerate(rows[:i]):
            if length[j] + 1 > length[i] and is_subset(previous, current):
                length[i] = length[j] + 1
                predecessor[i] = j
    cursor = max(range(len(rows)), key=length.__getitem__)
    chain = []
    while cursor >= 0:
        chain.append(rows[cursor])
        cursor = predecessor[cursor]
    return chain[::-1]


def column_supports(rows: list[int], width: int) -> dict[int, int]:
    support_to_characters: dict[int, int] = {}
    for j in range(width):
        char = 1 << j
        support = sum(1 << i for i, row in enumerate(rows) if row & char)
        if support:
            support_to_characters[support] = support_to_characters.get(support, 0) | char
    return support_to_characters


def conflict_components(supports: list[int]) -> list[list[int]]:
    neighbours: dict[int, list[int]] = {support: [] for support in supports}
    for i, a in enumerate(supports):
        for b in supports[i + 1:]:
            if conflict(a, b):
                neighbours[a].append(b)
                neighbours[b].append(a)

    unseen = set(supports)
    pieces = []
    for a in supports:
        if a in unseen:
            todo = [a]
            unseen.remove(a)
            piece = []
            while todo:
                here = todo.pop()
                piece.append(here)
                for nxt in neighbours[here]:
                    if nxt in unseen:
                        unseen.remove(nxt)
                        todo.append(nxt)
            pieces.append(piece)
    return pieces


@dataclass
class Vertex:
    state: int
    parents: tuple[int, ...]
    taxon: int | None = None


@dataclass
class Network:
    vertices: list[Vertex] = field(default_factory=lambda: [Vertex(0, ())])
    reticulations: int = 0

    def add(self, state: int, *parents: int, taxon: int | None = None) -> int:
        self.reticulations += len(parents) == 2
        self.vertices.append(Vertex(state, parents, taxon))
        return len(self.vertices) - 1

    def state(self, node: int) -> int:
        return self.vertices[node].state


def spine(network: Network, root: int, profiles: set[int]) -> dict[int, int]:
    """One mutation path through a longest chain, plus the off-chain outputs."""
    chain = longest_chain(profiles)
    active = 0
    for p in profiles:
        active |= p
    base = network.state(root)
    donor = root
    outputs = {0: root}
    for p in chain[1:]:
        donor = network.add(base | p, donor)
        outputs[p] = donor
    if chain[-1] != active:
        donor = network.add(base | active, donor)
    for p in sorted(profiles.difference(outputs)):
        outputs[p] = network.add(base | p, root, donor)
    return outputs


def direct_network(rows: list[int]) -> Network:
    network = Network()
    outputs = spine(network, 0, set(rows))
    occupied: dict[int, int] = {}
    for label, row in enumerate(rows):
        if row not in occupied:
            occupied[row] = network.add(row, outputs[row])
        network.add(row, occupied[row], taxon=label)
    return network


@dataclass
class Component:
    fibres: dict[int, int]
    column_count: int


def decomposed_network(rows: list[int], site_masks: dict[int, int]) -> tuple[Network, list[Component]]:
    sites = sorted(site_masks)
    clusters = {(1 << len(rows)) - 1}
    clusters.update(1 << i for i in range(len(rows)))
    singletons: dict[int, int] = {}
    components: dict[int, Component] = {}

    for sites_in_piece in conflict_components(sites):
        if len(sites_in_piece) == 1:
            support = sites_in_piece[0]
            singletons[support] = site_masks[support]
            clusters.add(support)
            continue

        char_mask = 0
        support = 0
        for site in sites_in_piece:
            char_mask |= site_masks[site]
            support |= site
        fibres: dict[int, int] = {}
        for label, row in enumerate(rows):
            if p := row & char_mask:
                fibres[p] = fibres.get(p, 0) | (1 << label)
        if support in components:
            raise AssertionError("distinct conflict components cannot have the same support")
        components[support] = Component(fibres, len(sites_in_piece))
        clusters.add(support)
        clusters.update(fibres.values())

    full = (1 << len(rows)) - 1
    children: dict[int, list[int]] = {c: [] for c in clusters}
    ordered = sorted(clusters, key=lambda bits: (bits.bit_count(), bits))
    for i, c in enumerate(ordered[:-1]):
        parent = next(other for other in ordered[i + 1:] if is_subset(c, other))
        children[parent].append(c)

    network = Network()
    todo = [(full, 0)]
    while todo:
        cluster, parent = todo.pop()
        state = network.state(parent) | singletons.get(cluster, 0)
        node = network.add(state, parent)
        if cluster in components:
            component = components[cluster]
            if set(children[cluster]) != set(component.fibres.values()):
                raise AssertionError("a component must refine exactly into its nonzero profile groups")
            outputs = spine(network, node, {0, *component.fibres})
            todo.extend((f, outputs[p]) for p, f in sorted(component.fibres.items(), reverse=True))
        elif children[cluster]:
            todo.extend((c, node) for c in reversed(children[cluster]))
        else:
            network.vertices[node].taxon = cluster.bit_length() - 1
    return network, list(components.values())


def peak(profiles: set[int]) -> set[int]:
    """Nonzero maximal profiles in the inclusion order."""
    return {p for p in profiles if p and
            not any(p != q and is_subset(p, q) for q in profiles)}


def union(profiles: set[int]) -> int:
    merged = 0
    for p in profiles:
        merged |= p
    return merged


@dataclass(frozen=True)
class Cut:
    profile: int
    column: int


@dataclass(frozen=True)
class Pay:
    target: set[int]
    donors: set[int]
    allowance: int


def schedule(profiles: set[int]) -> list[Cut | Pay]:
    """Strip singletons to exhaustion, then take the upper layers."""
    steps: list[Cut | Pay] = []
    current = profiles.copy()
    while len(current) > 1:
        once, multiple = 0, 0
        for p in current:
            multiple |= p & once
            once |= p
        private = once & ~multiple
        if private:
            column = private & -private
            p = next(q for q in current if q & column)
            steps.append(Cut(p, column))
            current.remove(p)
            current.add(p ^ column)
            continue
        top = peak(current)
        lower = current - top
        second = peak(lower)
        residual = lower - second
        donors = peak(residual)
        steps.append(Pay(current, donors, len(top) + len(second) + len(donors)))
        current = residual
    return steps


def replay(rows: list[int], steps: list[Cut | Pay]) -> Network:
    """Realize every profile, recording each new state at a reusable vertex."""
    network = Network()
    seen = {0: 0}

    def mix(p: int, a: int, b: int) -> None:
        assert p not in seen and a != b
        event = network.add(p, seen[a], seen[b])
        seen[p] = network.add(p, event)

    for step in reversed(steps):
        if isinstance(step, Cut):
            p = step.profile
            assert p not in seen
            seen[p] = network.add(p, seen[p ^ step.column])
            continue

        before = network.reticulations
        if step.target <= seen.keys():
            continue
        # Stop the backward scan at the largest available prefix union.
        requests = []
        base = 0
        for p in sorted(step.donors):
            donor = base | p
            if donor in seen:
                requests.clear()
            elif donor != base:
                requests.append((donor, p, base))
            base = donor

        for donor, p, prefix in requests:
            mix(donor, p, prefix)
            if step.target <= seen.keys():
                break
        if not step.target <= seen.keys():
            active = union(step.target)
            if active not in seen:
                seen[active] = network.add(active, seen[base])
            for p in sorted(step.target - seen.keys()):
                mix(p, 0, active)
        assert step.target <= seen.keys()
        assert network.reticulations - before <= step.allowance

    for label, row in enumerate(rows):
        network.add(row, seen[row], taxon=label)
    return network


def scheduled_network(rows: list[int], masks: dict[int, int]) -> tuple[Network, int, int]:
    """Choose a support order independent of the input column order."""
    order = sorted(masks)
    packed = [sum(1 << j for j, s in enumerate(order) if s >> i & 1)
              for i in range(len(rows))]
    steps = schedule(set(packed))
    network = replay(packed, steps)
    for vertex in network.vertices:
        vertex.state = sum(masks[s] for j, s in enumerate(order) if vertex.state >> j & 1)
    costs = [s.allowance for s in steps if isinstance(s, Pay)]
    return network, len(costs), sum(costs)


def contained(edge: tuple[int, int], other: tuple[int, int]) -> bool:
    labels = edge[0] | edge[1]
    return all((labels & site) in (0, labels) for site in other)


def packing(masks: dict[int, int]) -> list[tuple[int, int]]:
    """Greedy separated conflicts, in support order."""
    chosen: list[tuple[int, int]] = []
    supports = sorted(masks)
    for i, a in enumerate(supports):
        for b in supports[i + 1:]:
            edge = (a, b)
            if conflict(a, b) and all(contained(edge, e) or contained(e, edge) for e in chosen):
                chosen.append(edge)
    return chosen


def solve(strings: list[str]) -> dict:
    if not strings:
        raise ValueError("give at least one binary row")
    width = len(strings[0])
    if any(len(row) != width or set(row).difference("01") for row in strings):
        raise ValueError("rows must have the same length and contain only 0 and 1")
    rows = [int(row, 2) if row else 0 for row in strings]
    if 0 not in rows:
        raise ValueError("one observed row must be all zeros")

    site_masks = column_supports(rows, width)
    split, components = decomposed_network(rows, site_masks)
    direct = direct_network(rows)
    peel, rounds, allowance = scheduled_network(rows, site_masks)
    choices = {"components": split, "global": direct, "schedule": peel}
    name = min(choices, key=lambda key: choices[key].reticulations)
    best = choices[name]
    basic = max(len(components), len(set(rows)) - len(site_masks) - 1,
                *(len(comp.fibres) - comp.column_count for comp in components))
    excess = sum(max(0, len(c.fibres) - 1 - c.column_count) for c in components)
    aggregate = excess + int(excess > 0)
    witness = packing(site_masks)
    adjusted = 2 * allowance + 3 * rounds * (rounds - 1)
    charge = (adjusted + 18 * rounds - 1) // (18 * rounds) if rounds else 0
    lower = max(basic, aggregate, len(witness), rounds, charge)
    return {
        "lower_bound": lower,
        "basic_lower_bound": basic,
        "aggregate_lower_bound": aggregate,
        "packing": witness,
        "rounds": rounds,
        "charge_lower_bound": charge,
        "schedule_allowance": allowance,
        "schedule_cost": peel.reticulations,
        "selected": name,
        "upper_bound": best.reticulations,
        "global_spine_bound": direct.reticulations,
        "component_spine_bound": split.reticulations,
        "conflict_components": len(components),
        "vertices": [
            {
                "state": format(v.state, f"0{width}b") if width else "",
                "parents": list(v.parents),
                "taxon": v.taxon,
            }
            for v in best.vertices
        ],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", nargs="+", help="equal-length binary rows, including an all-zero row")
    args = parser.parse_args()
    try:
        result = solve(args.rows)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
