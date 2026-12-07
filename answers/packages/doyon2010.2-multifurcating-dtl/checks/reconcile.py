"""Exact reconciliation of a soft gene tree against hard, dated species divergences."""

import argparse
from dataclasses import dataclass
import json
from pathlib import Path


@dataclass(frozen=True, slots=True)
class Segment:
    node: int
    slice: int


@dataclass(frozen=True, slots=True)
class Assignment:
    """Persistent list containing the selected daughters and their continuation witnesses."""

    next: "Assignment | None"
    event: "Event"


@dataclass(frozen=True, slots=True)
class Event:
    kind: str
    segment: Segment
    cost: int
    children: tuple["Event", ...] = ()
    occupied: Assignment | None = None


@dataclass(frozen=True, slots=True)
class Species:
    layers: list[list[Segment]]
    below: dict[Segment, tuple[Segment, ...]]
    leaves: dict[Segment, str]
    root: Segment


def slice_species(raw):
    """Parse species vertices in postorder and rank distinct dates."""
    if not isinstance(raw, list) or not raw:
        raise ValueError("species needs a nonempty postorder list")
    parents = {}
    dates = []
    children = []
    labels = {}
    for index, row in enumerate(raw):
        date = row["date"]
        daughter_ids = tuple(row.get("children", ()))
        if type(date) is not int or date < 0:
            raise ValueError("species dates must be nonnegative integers")
        if daughter_ids:
            if len(daughter_ids) < 2 or "taxon" in row:
                raise ValueError("a species divergence needs at least two daughters")
            for daughter in daughter_ids:
                if type(daughter) is not int or not 0 <= daughter < index or daughter in parents:
                    raise ValueError("each daughter must occur once and precede its parent")
                if dates[daughter] >= date:
                    raise ValueError("species dates must increase on every path to the root")
                parents[daughter] = index
        else:
            label = row.get("taxon")
            if date != 0 or not isinstance(label, str) or label in labels:
                raise ValueError("species leaves need distinct taxon names and date zero")
            labels[label] = index
        dates.append(date)
        children.append(daughter_ids)
    if len(parents) != len(raw) - 1:
        raise ValueError("species vertices must form a single tree")
    ranks = {date: i for i, date in enumerate(sorted(set(dates)))}
    layers = [[] for _ in ranks]
    below = {}
    root = Segment(len(raw) - 1, ranks[dates[-1]])
    for node, date in enumerate(dates):
        bottom = ranks[date]
        top = ranks[dates[parents[node]]] if node in parents else bottom + 1
        for layer in range(bottom, top):
            segment = Segment(node, layer)
            layers[layer].append(segment)
            if layer > bottom:
                below[segment] = (Segment(node, layer - 1),)
            else:
                below[segment] = tuple(Segment(daughter, layer - 1)
                                       for daughter in children[node])
    return Species(layers, below, {Segment(i, 0): label for label, i in labels.items()}, root)


def submasks(mask):
    current = mask
    while current:
        yield current
        current = (current - 1) & mask


def receivers(events):
    """Best two distinct locations, with ties resolved in encounter order."""
    first, second = None, None
    for event in events:
        if event is None:
            continue
        if first is None or event.cost < first.cost:
            first, second = event, first
        elif second is None or event.cost < second.cost:
            second = event
    return first, second


def other(best, donor):
    first, second = best
    return second if first is not None and first.segment == donor else first


def cross_daughters(daughters, profiles, full, loss):
    """Assign disjoint nonempty masks to daughters or pay for unused daughters."""
    states = {0: (0, None)}
    for daughter in daughters:
        next_states = {mask: (cost + loss, choices)
                       for mask, (cost, choices) in states.items()}
        for mask, (cost, choices) in states.items():
            for group in submasks(full ^ mask):
                continuation = profiles[group].get(daughter)
                if continuation is not None:
                    total = cost + continuation.cost
                    combined = mask | group
                    previous = next_states.get(combined)
                    if previous is None or total < previous[0]:
                        next_states[combined] = (total, Assignment(choices, continuation))
        states = next_states
    return states


def first_event(previous, kind, segment, price, *children):
    if all(child is not None for child in children):
        total = price + sum(child.cost for child in children)
        if previous is None or total < previous.cost:
            return Event(kind, segment, total, children)
    return previous


def close_transfers(layer, exits, extra):
    best = receivers(exits.values())
    return {segment: first_event(exits[segment], "TL", segment, extra, other(best, segment))
            for segment in layer}


def leaf_profile(species, taxon, extra, loss):
    costs = {}
    for layer in species.layers:
        exits = {}
        for segment in layer:
            daughters = species.below[segment]
            if len(daughters) <= 1:
                exits[segment] = first_event(None, "pass", segment, 0,
                                             costs[daughters[0]]) if daughters else None
                if species.leaves.get(segment) == taxon:
                    exits[segment] = Event("present", segment, 0)
                continue
            exits[segment] = None
            for daughter in daughters:
                exits[segment] = first_event(exits[segment], "SL", segment,
                                             (len(daughters) - 1) * loss, costs[daughter])
        costs.update(close_transfers(layer, exits, extra))
    return costs


def combine(species, child_profiles, duplication, transfer, loss):
    full = (1 << len(child_profiles)) - 1
    profiles = [{} for _ in range(full + 1)]
    for index, profile in enumerate(child_profiles):
        profiles[1 << index] = profile

    for layer in species.layers:
        boundary = {segment: cross_daughters(daughters, profiles, full, loss)
                    for segment in layer
                    if len(daughters := species.below[segment]) >= 2}
        best = {}
        for mask in range(1, full + 1):  # Each proper submask has a smaller integer value.
            profile = profiles[mask]
            if mask & (mask - 1):
                exits = {}
                for segment in layer:
                    daughters = species.below[segment]
                    candidate = None
                    if len(daughters) == 1:
                        candidate = first_event(None, "pass", segment, 0, profile.get(daughters[0]))
                    elif segment in boundary:
                        assignment = boundary[segment].get(mask)
                        if assignment is not None:
                            cost, occupied = assignment
                            candidate = Event("species", segment, cost, occupied=occupied)
                    for stay in submasks(mask & (mask - 1)):
                        # Also consider subsets containing the lowest set bit in the transfer
                        # direction. Each bipartition contributes one D and both T choices.
                        complement = mask ^ stay
                        resident, moved = profiles[stay][segment], profiles[complement][segment]
                        candidate = first_event(candidate, "D", segment, duplication, resident, moved)
                        candidate = first_event(candidate, "T", segment, transfer, resident,
                                                other(best[complement], segment))
                        candidate = first_event(candidate, "T", segment, transfer, moved,
                                                other(best[stay], segment))
                    exits[segment] = candidate
                profile.update(close_transfers(layer, exits, transfer + loss))
            best[mask] = receivers(profile[segment] for segment in layer)
    return profiles[full]


def minimum_matching(events):
    """Rectangular Hungarian assignment, omitting unavailable continuations."""
    row_count, column_count = len(events), len(events[0])
    row_potential = [0] * (row_count + 1)
    column_potential = [0] * (column_count + 1)
    matched = [0] * (column_count + 1)
    for row in range(1, row_count + 1):
        matched[0] = row
        current = 0
        used = [False] * (column_count + 1)
        slack = [None] * (column_count + 1)
        predecessor = [0] * (column_count + 1)
        while True:
            used[current] = True
            active = matched[current]
            change = None
            for column in range(1, column_count + 1):
                if used[column]:
                    continue
                event = events[active - 1][column - 1]
                if event is not None:
                    reduced = event.cost - row_potential[active] - column_potential[column]
                    if slack[column] is None or reduced < slack[column]:
                        slack[column], predecessor[column] = reduced, current
                if slack[column] is not None and (change is None or slack[column] < change):
                    change, closest = slack[column], column
            if change is None:
                return None
            for column in range(column_count + 1):
                if used[column]:
                    row_potential[matched[column]] += change
                    column_potential[column] -= change
                elif slack[column] is not None:
                    slack[column] -= change
            current = closest
            if matched[current] == 0:
                break
        while current:
            before = predecessor[current]
            matched[current] = matched[before]
            current = before
    return [events[row - 1][column - 1]
            for column, row in enumerate(matched[1:], 1) if row]


def hard_combine(species, child_profiles, transfer, loss):
    """Keep the vertex intact, allowing SL before one simultaneous speciation."""
    arity = len(child_profiles)
    costs = {}
    for layer in species.layers:
        exits = {}
        for segment in layer:
            daughters = species.below[segment]
            candidate = None
            if daughters:
                kind = "pass" if len(daughters) == 1 else "SL"
                price = (len(daughters) - 1) * loss
                for daughter in daughters:
                    candidate = first_event(candidate, kind, segment, price, costs[daughter])
            if len(daughters) >= arity:
                assignment = minimum_matching([[p[daughter] for daughter in daughters]
                                               for p in child_profiles])
                if assignment is not None:
                    cost = (len(daughters) - arity) * loss + sum(event.cost for event in assignment)
                    if candidate is None or cost < candidate.cost:
                        occupied = None
                        for event in assignment:
                            occupied = Assignment(occupied, event)
                        candidate = Event("species", segment, cost, occupied=occupied)
            exits[segment] = candidate
        costs.update(close_transfers(layer, exits, transfer + loss))
    return costs


def reconcile(species, gene, costs, hard_polytomies=False):
    """Return an optimum witness starting on the artificial species-root stem."""
    if set(costs) != {"duplication", "transfer", "loss"} or any(
            type(cost) is not int or cost < 0 for cost in costs.values()):
        raise ValueError("provide three nonnegative integer event costs")
    taxa = set(species.leaves.values())

    def profile(tree):
        if isinstance(tree, str) and tree in taxa:
            return leaf_profile(species, tree, costs["transfer"] + costs["loss"], costs["loss"])
        if not isinstance(tree, (tuple, list)) or len(tree) < 2:
            raise ValueError("a gene vertex needs a known taxon or at least two children")
        children = [profile(child) for child in tree]
        if hard_polytomies and len(children) > 2:
            return hard_combine(species, children, costs["transfer"], costs["loss"])
        return combine(species, children, **costs)

    return profile(gene)[species.root]


def children_of(event):
    if event.kind != "species":
        return event.children
    children = []
    selected = event.occupied
    while selected is not None:
        children.append(selected.event)
        selected = selected.next
    return tuple(reversed(children))


def json_witness(event):
    if event is None:
        return None
    return {"event": event.kind, "segment": [event.segment.node, event.segment.slice],
            "cost": event.cost, "children": [json_witness(child) for child in children_of(event)]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path, help="JSON file containing species, gene, and costs")
    args = parser.parse_args()
    data = json.loads(args.instance.read_text())
    hard = data.get("hard_polytomies", False)
    if type(hard) is not bool:
        raise ValueError("hard_polytomies must be a Boolean")
    event = reconcile(slice_species(data["species"]), data["gene"], data["costs"], hard)
    print(json.dumps(json_witness(event), indent=2))


if __name__ == "__main__":
    main()
