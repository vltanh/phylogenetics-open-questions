"""Exact fixed-direction oracle for a tree of bags with small ordered traces."""

from itertools import combinations, product

from blocks import glue
from polytope import block_support, dot


def traces(sequences, rows):
    """All complete ordered traces on a separator's rows."""
    initial = (0,) * len(rows)
    sizes = tuple(len(sequences[i]) for i in rows)
    if len(rows) <= 1:
        return (tuple(((rows[0], j),) for j in range(sizes[0])) if rows else (),)
    results = []
    pending = [(initial, ())]
    while pending:
        prefix, path = pending.pop()
        if prefix == sizes:
            results.append(path)
            continue
        active = [i for i, (pos, length) in enumerate(zip(prefix, sizes)) if pos < length]
        for r in range(1, len(active) + 1):
            for used in combinations(active, r):
                move = tuple((rows[i], prefix[i]) for i in used)
                successor = tuple(pos + (i in used) for i, pos in enumerate(prefix))
                pending.append((successor, (*path, move)))
    return tuple(results)


def separator_support(sequences, bags, parents, ownership, scoring, objectives):
    """Ownership assigns one scored-edge dictionary to each bag. Root index is zero."""
    if not bags or len(parents) != len(bags) or len(ownership) != len(bags) or parents[0] is not None:
        raise ValueError("expected a rooted tree and one ownership record per bag")
    children = [[] for _ in bags]
    scopes = [()]
    owners = set()
    for i, bag in enumerate(bags):
        for u, v in ownership[i]:
            if not (u in bag and v in bag and u < v) or (u, v) in owners:
                raise ValueError("each scored pair needs one owner containing its endpoints")
            owners.add((u, v))
        if i:
            parent = parents[i]
            if not 0 <= parent < i:
                raise ValueError("each parent must precede its children")
            children[parent].append(i)
            scopes.append(tuple(sorted(bag & bags[parent])))

    for row in range(len(sequences)):
        occupied = {i for i, bag in enumerate(bags) if row in bag}
        joined = sum(parents[i] in occupied for i in occupied)
        if not occupied or joined != len(occupied) - 1:
            raise ValueError("every row must occur in a connected set of bags")

    table = [{} for _ in bags]
    known_traces = {}
    for i in reversed(range(len(bags))):
        scope_families = {scopes[i]: []}
        for j in children[i]:
            scope_families.setdefault(scopes[j], []).append(j)

        scopes_here = tuple(scope_families)
        options = []
        for scope, family in scope_families.items():
            if scope not in known_traces:
                known_traces[scope] = traces(sequences, scope)
            candidates = known_traces[scope]
            options.append(tuple(t for t in candidates if all(t in table[j] for j in family)))

        for choices in product(*options):
            required = tuple(zip(scopes_here, choices))
            local = block_support(sequences, tuple(sorted(bags[i])), ownership[i], scoring,
                                  objectives, required)
            if local is None:
                continue
            summary, columns = local
            component_alignments = [columns]
            for (scope, child_trace) in required:
                for j in scope_families[scope]:
                    sub_summary, sub_alignments = table[j][child_trace]
                    summary = tuple(a + b for a, b in zip(summary, sub_summary))
                    component_alignments.extend(sub_alignments)

            own_trace = choices[0]
            incumbent = table[i].get(own_trace)
            rank = tuple(dot(summary, w) for w in objectives)
            if incumbent is None or tuple(dot(incumbent[0], w) for w in objectives) < rank:
                table[i][own_trace] = summary, component_alignments

    if () not in table[0]:
        raise ValueError("the supplied tree of bags has no compatible traces")
    summary, alignments = table[0][()]
    return summary, glue(alignments)
