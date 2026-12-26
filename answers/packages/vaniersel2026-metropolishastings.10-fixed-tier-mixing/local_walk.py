"""A local Metropolis walk on fixed-rank rooted network multigraphs."""

from argparse import ArgumentParser
from itertools import permutations, product
from random import Random
import json


ROOT = (0, 0)
TREE = (1, 0)
RETIC = (2, 0)


def neighborhoods(kinds, arcs):
    parents = [[] for _ in kinds]
    children = [[] for _ in kinds]
    for u, v in arcs:
        parents[v].append(u)
        children[u].append(v)
    return parents, children


def is_acyclic(kinds, arcs):
    parents, children = neighborhoods(kinds, arcs)
    pending = [len(row) for row in parents]
    queue = [i for i, count in enumerate(pending) if count == 0]
    for u in queue:
        for v in children[u]:
            pending[v] -= 1
            if pending[v] == 0:
                queue.append(v)
    return len(queue) == len(kinds)


def canonical(kinds, arcs):
    """Cut one incoming arc per reticulation and minimize paired-marker trees."""
    retics = [v for v, kind in enumerate(kinds) if kind == RETIC]
    in_slots = {v: [] for v in retics}
    for i, (_, v) in enumerate(arcs):
        if v in in_slots:
            in_slots[v].append(i)
    best = None
    for slots in product(*(in_slots[v] for v in retics)):
        for numbering in permutations(range(len(retics))):
            cut = {i: k for i, k in zip(slots, numbering, strict=True)}
            kept = [[] for _ in kinds]
            markers = [[] for _ in kinds]
            for i, (u, v) in enumerate(arcs):
                if i in cut:
                    markers[u].append((4, cut[i]))
                    markers[v].append((5, cut[i]))
                else:
                    kept[u].append(v)
            order = [0]
            for v in order:
                order.extend(kept[v])
            code = {}
            for v in reversed(order):
                branches = sorted(markers[v] + [code[w] for w in kept[v]])
                code[v] = kinds[v] if kinds[v][0] == 3 else (0, *branches)
            if best is None or code[0] < best:
                best = code[0]
    return best


def detach(arcs, t, h):
    """Suppress a tree-reticulation pair after removing its cross arc."""
    core = tuple((u, v) for u, v in arcs if u not in {t, h} and v not in {t, h})
    (p,) = (u for u, v in arcs if v == t)
    (d,) = (v for u, v in arcs if u == h)
    if arcs.count((t, h)) == 2:
        return core + ((p, d),), len(core), len(core)
    (c,) = (v for u, v in arcs if u == t and v != h)
    (q,) = (u for u, v in arcs if v == h and u != t)
    return core + ((p, c), (q, d)), len(core), len(core) + 1


def attach(core, t, h, tail_slot, head_slot):
    a, b = core[tail_slot]
    if tail_slot == head_slot:
        kept = tuple(e for i, e in enumerate(core) if i != tail_slot)
        return kept + ((a, t), (t, h), (t, h), (h, b))
    c, d = core[head_slot]
    kept = tuple(e for i, e in enumerate(core) if i not in {tail_slot, head_slot})
    return kept + ((a, t), (t, b), (c, h), (h, d), (t, h))


def tail_moves(kinds, arcs):
    """Prune the child on one arc from a tree vertex, and reattach on a core arc."""
    parents, children = neighborhoods(kinds, arcs)
    for t, kind in enumerate(kinds):
        if kind != TREE:
            continue
        (p,) = parents[t]
        a, b = children[t]
        core_edges = tuple(e for e in arcs if t not in e)
        for keep, move in {(a, b), (b, a)}:
            core = core_edges + ((p, keep),)
            for i, (u, v) in enumerate(core):
                kept = core[:i] + core[i + 1:]
                yield kept + ((u, t), (t, v), (t, move))


def neighbors(kinds, arcs):
    start = canonical(kinds, arcs)
    result = {}

    def record(candidate):
        if is_acyclic(kinds, candidate):
            code = canonical(kinds, candidate)
            if code != start:
                result.setdefault(code, candidate)

    for candidate in tail_moves(kinds, arcs):
        record(candidate)
    for t, h in set(arcs):
        if kinds[t] == TREE and kinds[h] == RETIC:
            core, tail_slot, head_slot = detach(arcs, t, h)
            for i in range(len(core)):
                record(attach(core, t, h, i, head_slot))
                record(attach(core, t, h, tail_slot, i))
    return result


def staged_path(kinds, arcs):
    """Move all reticulations into serial parallel pairs on the stem."""
    body_root = 0
    saved = set()
    yield arcs
    for _ in range(kinds.count(RETIC)):
        parents, children = neighborhoods(kinds, arcs)
        pending = [len(row) for row in parents]
        queue = [0]
        for h in queue:
            if kinds[h] == RETIC and h not in saved:
                break
            for v in children[h]:
                pending[v] -= 1
                if pending[v] == 0:
                    queue.append(v)
        t = min(v for v in parents[h] if kinds[v] == TREE)
        core, _, head_slot = detach(arcs, t, h)
        (stem,) = (i for i, (u, _) in enumerate(core) if u == body_root)
        yield attach(core, t, h, stem, head_slot)
        arcs = attach(core, t, h, stem, stem)
        yield arcs
        saved.add(h)
        body_root = h


def simple_seed(n, r):
    """Build an n-leaf stem-rooted caterpillar with r simple reticulation pairs."""
    kinds = [ROOT]
    arcs = []

    def node(kind):
        kinds.append(kind)
        return len(kinds) - 1

    p = 0
    leaves = [node((3, label)) for label in range(n)]
    for leaf in leaves[:-1]:
        t = node(TREE)
        arcs.extend(((p, t), (t, leaf)))
        p = t
    arcs.append((p, leaves[-1]))
    for _ in range(r):
        slots = [next(i for i, (_, v) in enumerate(arcs) if v == leaf) for leaf in leaves[:2]]
        t, h = node(TREE), node(RETIC)
        arcs = list(attach(tuple(arcs), t, h, *slots))
    return tuple(kinds), tuple(arcs)


def one_step(kinds, arcs, rng):
    if rng.randrange(2) == 0:
        return arcs
    adjacent = neighbors(kinds, arcs)
    if not adjacent:
        return arcs
    candidate = rng.choice(list(adjacent.values()))
    reverse_degree = len(neighbors(kinds, candidate))
    return candidate if rng.randrange(reverse_degree) < len(adjacent) else arcs


def trace_step(kinds, arcs, rng):
    count = 0
    while True:
        arcs = one_step(kinds, arcs, rng)
        count += 1
        if len(arcs) == len(set(arcs)):
            return arcs, count


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("leaves", type=int)
    parser.add_argument("reticulations", type=int)
    parser.add_argument("steps", type=int, help="number of visits to the simple tier after the start")
    parser.add_argument("--seed", type=int, default=12345)
    args = parser.parse_args()
    if args.leaves < 2 or min(args.reticulations, args.steps) < 0:
        parser.error("Require at least two leaves and nonnegative reticulations and steps")
    kinds, arcs = simple_seed(args.leaves, args.reticulations)
    rng = Random(args.seed)
    master_steps = 0
    for _ in range(args.steps):
        arcs, consumed = trace_step(kinds, arcs, rng)
        master_steps += consumed
    print(json.dumps({"kinds": kinds, "arcs": arcs, "trace_steps": args.steps,
                      "master_steps": master_steps}))


if __name__ == "__main__":
    main()
