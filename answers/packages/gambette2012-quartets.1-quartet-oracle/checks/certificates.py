"""Optional certificates for literal graph reductions.

Each step corresponds to a proved Lean Reduction constructor (with relabeling
and quartet symmetries). The Python parser/checker is not extracted from Lean.
"""

from oracle import subset_witness


def component(g, start, missing=None):
    seen, todo = {start}, [start]
    for u in todo:
        for v in g[u]:
            if missing is not None and {u, v} == set(missing):
                continue
            if v not in seen:
                seen.add(v)
                todo.append(v)
    return seen


def remove(g, vertices):
    for u in vertices:
        for v in list(g[u]):
            g[v].discard(u)
    for u in vertices:
        del g[u]


def snapshot(g, terminals):
    return {
        "vertices": sorted(g),
        "edges": [[u, v] for u in sorted(g) for v in sorted(g[u]) if u < v],
        "terminals": list(terminals),
    }


def certify(g, terminals):
    g = {u: set(vs) for u, vs in enumerate(g)}
    terminals, steps = list(terminals), []
    while True:
        changed = False
        for u in sorted(g):
            for v in sorted(g[u]):
                if u > v:
                    continue
                side = component(g, v, (u, v))
                if u in side:
                    continue
                indices = [i for i, t in enumerate(terminals) if t in side]
                if len(indices) > 2:
                    side = set(g) - side
                    u, v = v, u
                    indices = [i for i, t in enumerate(terminals) if t in side]
                if len(indices) == 2:
                    return {
                        "steps": steps,
                        "end": {
                            "kind": "split",
                            "bridge": [u, v],
                            "side": sorted(side),
                            "answer": set(indices) in ({0, 1}, {2, 3}),
                        },
                    }
                step = {
                    "kind": "prune" if not indices else "move",
                    "bridge": [u, v],
                    "side": sorted(side),
                }
                if indices:
                    step["terminal_index"] = indices[0]
                    terminals[indices[0]] = u
                steps.append(step)
                remove(g, side)
                changed = True
                break
            if changed:
                break
        if changed:
            continue
        for u in sorted(g):
            if u not in terminals and len(g[u]) == 2:
                p, q = sorted(g[u])
                steps.append({"kind": "suppress", "vertex": u, "neighbors": [p, q]})
                remove(g, {u})
                g[p].add(q)
                g[q].add(p)
                changed = True
                break
        if not changed:
            ids = sorted(g)
            index = {v: i for i, v in enumerate(ids)}
            small = [{index[v] for v in g[u]} for u in ids]
            witness = subset_witness(small, *(index[v] for v in terminals))
            return {
                "steps": steps,
                "end": {
                    "kind": "kernel",
                    **snapshot(g, terminals),
                    "witness": None if witness is None else [ids[i] for i in witness],
                    "answer": witness is not None,
                },
            }


def check_certificate(g, terminals, certificate):
    g = {u: set(vs) for u, vs in enumerate(g)}
    if any(v not in g or u == v or u not in g[v] for u in g for v in g[u]):
        raise ValueError("Certificates require a simple undirected input graph")
    if not g or component(g, min(g)) != set(g):
        raise ValueError("Certificates require a connected input graph")
    terminals = list(terminals)
    if len(terminals) != 4 or any(x not in g for x in terminals):
        raise ValueError("Every terminal must be an input vertex")
    for step in certificate["steps"]:
        if step["kind"] == "suppress":
            v = step["vertex"]
            p, q = step["neighbors"]
            if v in terminals or v not in g or g[v] != {p, q} or p == q:
                raise ValueError("Invalid degree-two suppression")
            remove(g, {v})
            g[p].add(q)
            g[q].add(p)
            continue
        if step["kind"] not in ("move", "prune"):
            raise ValueError("Unknown reduction rule")
        p, q = step["bridge"]
        side = set(step["side"])
        if p not in g or q not in g[p] or p in side or component(g, q, (p, q)) != side:
            raise ValueError("Invalid bridge side")
        indices = [i for i, t in enumerate(terminals) if t in side]
        if step["kind"] == "prune":
            if indices:
                raise ValueError("Pruning a marked branch")
        else:
            if indices != [step["terminal_index"]]:
                raise ValueError("Moving a branch with other terminals")
            terminals[indices[0]] = p
        remove(g, side)
    end = certificate["end"]
    if end["kind"] == "split":
        p, q = end["bridge"]
        side = set(end["side"])
        if p not in g or q not in g[p] or p in side or component(g, q, (p, q)) != side:
            raise ValueError("Invalid final bridge")
        indices = {i for i, t in enumerate(terminals) if t in side}
        if len(indices) != 2:
            raise ValueError("The final bridge is not a two-two split")
        answer = indices in ({0, 1}, {2, 3})
    elif end["kind"] == "kernel":
        if any(end[k] != value for k, value in snapshot(g, terminals).items()):
            raise ValueError("Incorrect final graph")
        ids = sorted(g)
        index = {v: i for i, v in enumerate(ids)}
        small = [{index[v] for v in g[u]} for u in ids]
        answer = subset_witness(small, *(index[v] for v in terminals)) is not None
        witness = end["witness"]
        if answer != (witness is not None):
            raise ValueError("Provide a witness exactly for a positive answer")
        if answer:
            s = set(witness)
            if (
                not s <= set(g)
                or not {terminals[0], terminals[1]} <= s
                or {terminals[2], terminals[3]} & s
            ):
                raise ValueError("Incorrect witness terminal colors")
            for a, b, allowed in (
                (terminals[0], terminals[1], s),
                (terminals[2], terminals[3], set(g) - s),
            ):
                induced = {u: g[u] & allowed for u in allowed}
                if b not in component(induced, a):
                    raise ValueError("Disconnected witness color")
    else:
        raise ValueError("Unknown final certificate")
    if end["answer"] is not answer:
        raise ValueError("Incorrect claimed answer")
    return answer
