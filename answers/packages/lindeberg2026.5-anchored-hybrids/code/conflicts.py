"""Optimize partially prescribed anchored antichains by coloring active data leaves."""

from itertools import combinations

from anchored import antichain_components, anchored_network
from coloring import minimum_coloring, partial_instance


def solve_partial(rows, required, excluded, *, per_block=False):
    if len(set(rows)) != len(rows) or any(not isinstance(row, str) for row in rows):
        raise ValueError("use distinct string names for rows")
    if any(not isinstance(x, str) for x in required):
        raise ValueError("use string names for leaves")
    for spec in (required, excluded):
        if any(isinstance(a, str) for a in spec.values()):
            raise ValueError("each data leaf needs a collection of row names")
    yes = {x: frozenset(a) for x, a in required.items()}
    no = {x: frozenset(a) for x, a in excluded.items()}
    instance = partial_instance(rows, yes, no)
    if any(yes[x] & no[x] for x in yes):
        raise ValueError("contradictory memberships")
    active = sorted(x for x, a in yes.items() if len(a) >= 2)
    groups = antichain_components(rows, {yes[x] for x in active})
    key = {x: groups[min(yes[x])] if per_block else None for x in active}
    edges = [(x, y) for x, y in combinations(active, 2)
             if key[x] == key[y] and (yes[x] & no[y] or yes[y] & no[x])]
    colors = minimum_coloring(active, edges)
    merged = {}
    for x in active:
        merged.setdefault((key[x], colors[x]), set()).update(yes[x])
    completed = {x: sorted(merged[key[x], colors[x]] if x in colors else yes[x]) for x in yes}
    result = anchored_network({i: None for i in rows}, completed)
    result.update(instance)
    result["hybrid_vertices"] = result.pop("minimum_hybrid_vertices")
    result["maximum_block_hybrids"] = result.pop("minimum_maximum_block_hybrids")
    result["completion"] = completed
    result["coloring"] = colors
    result["objective"] = "maximum_block_hybrids" if per_block else "hybrid_vertices"
    result["optimum"] = result[result["objective"]]
    return result
