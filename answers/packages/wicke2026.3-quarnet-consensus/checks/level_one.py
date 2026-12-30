"""Exact weighted tf-quarnet consensus on semi-directed binary level-1 graphs."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
import argparse
import json
from pathlib import Path


def require(test, reason):
    if not test:
        raise ValueError(reason)


def valid_names(items):
    return all(isinstance(name, str) and name for name in items)


def submasks(mask):
    part = mask
    while part:
        yield part
        part = (part-1) & mask


def split(q, first):
    return "split", min(first, q ^ first)


def tree_path(parent, u, v):
    first = []
    while u is not None:
        first.append(u)
        u = parent[u]
    second = []
    while v not in first:
        second.append(v)
        v = parent[v]
    return first[:first.index(v)+1] + second[::-1]


class Network:
    """Cycle words and bridge sides read from an unrooted labelled graph."""

    def __init__(self, raw, bits):
        require(isinstance(raw, dict) and set(raw) == {"edges", "labels", "hybrids"},
                "A network has edges, labels and hybrids")
        labels, marks = raw["labels"], raw["hybrids"]
        require(isinstance(labels, dict) and valid_names(labels) and valid_names(labels.values()),
                "Leaf labels map vertex names to taxon names")
        require(len(labels) == len(bits) and set(labels.values()) == set(bits), "Taxon mismatch")
        require(isinstance(marks, list) and valid_names(marks)
                and len(set(marks)) == len(marks), "Invalid hybrid list")
        require(isinstance(raw["edges"], list), "Expected a list of edges")
        adj = defaultdict(set)
        for edge in raw["edges"]:
            require(isinstance(edge, list) and len(edge) == 2 and valid_names(edge), "Malformed edge")
            a, b = edge
            require(a != b and b not in adj[a], "Graphs must be simple")
            adj[a].add(b)
            adj[b].add(a)
        require(set(labels) <= adj.keys() and set(marks) <= adj.keys(), "Unknown node")
        require(all(len(neighbors) == (1 if x in labels else 3) for x, neighbors in adj.items()),
                "Expected degree one at labelled leaves and degree three elsewhere")
        root = next(iter(labels))
        parent = {root: None}
        stack = [root]
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if v not in parent:
                    parent[v] = u
                    stack.append(v)
        require(len(parent) == len(adj), "Disconnected graph")

        def side(start, removed):
            seen = set(removed)
            seen.add(start)
            todo = [start]
            result = 0
            while todo:
                x = todo.pop()
                if x in labels:
                    result |= bits[labels[x]]
                for y in adj[x] - seen:
                    seen.add(y)
                    todo.append(y)
            return result

        used = set()
        self.cycles = []
        cycle_edges = set()
        available = sum(bits.values())
        for u, v in raw["edges"]:
            if u == parent[v] or v == parent[u]:
                continue
            word = tree_path(parent, u, v)
            require(len(word) >= 4 and used.isdisjoint(word),
                    "Expected vertex-disjoint cycles of length at least four")
            hybrid = set(word).intersection(marks)
            require(len(hybrid) == 1, "Exactly one hybrid per cycle is required")
            used.update(word)
            pos = word.index(next(iter(hybrid)))
            word = word[pos:] + word[:pos]
            cycle_edges.update(frozenset((a, b)) for a, b in zip(word, word[1:]+word[:1]))
            arms = tuple(side(w, word) for w in word)
            require(all(arms), "Empty attachment")
            self.cycles.append(arms)
            available &= ~arms[0]
        require(set(marks) <= used, "Hybrid outside all cycles")
        require(available, "No common root position for the marked hybrid edges")
        self.outgroups = available
        self.cuts = [side(u, {v}) for u, v in raw["edges"]
                     if frozenset((u, v)) not in cycle_edges]

    def view(self, q):
        for side in self.cuts:
            if (q & side).bit_count() == 2:
                return split(q, q & side)
        for arms in self.cycles:
            hits = [q & arm for arm in arms if q & arm]
            if len(hits) == 4:
                if q & arms[0]:
                    return "cycle", hits[0], hits[2]
                return split(q, hits[0] | hits[1])
        raise AssertionError("A quartet must have a central split or a four-way blob")


def taxon_bits(taxa):
    require(isinstance(taxa, list) and valid_names(taxa) and len(taxa) >= 4
            and len(set(taxa)) == len(taxa), "Provide distinct taxa, at least four")
    return {name: 1 << i for i, name in enumerate(taxa)}


def frequencies(data, bits):
    require(set(data) <= {"taxa", "profile", "rows"}, "Unexpected input field")
    freq = defaultdict(Counter)
    profile, rows = data.get("profile", []), data.get("rows", [])
    require(isinstance(profile, list) and isinstance(rows, list), "Expected profile and row lists")
    for raw in profile:
        graph = Network(raw, bits)
        for quartet in combinations(bits.values(), 4):
            q = sum(quartet)
            freq[q][graph.view(q)] += 1
    for row in rows:
        require(isinstance(row, dict) and (set(row)-{"weight"} in ({"cycle"}, {"split"})),
                "Each row requires one cycle or split")
        kind = "cycle" if "cycle" in row else "split"
        names, weight = row[kind], row.get("weight", 1)
        require(isinstance(names, list) and len(names) == 4 and valid_names(names)
                and len(set(names)) == 4 and set(names) <= bits.keys(), "Malformed quartet")
        require(type(weight) is int and weight >= 0, "Expected a nonnegative integer weight")
        a, b, c, d = map(bits.__getitem__, names)
        q = a | b | c | d
        code = split(q, a | b) if kind == "split" else ("cycle", a, c)
        freq[q][code] += weight
    return freq


def cluster_charges(s, h, costs):
    for q, total, counts in costs:
        if (q & s).bit_count() >= 3 and (q & h).bit_count() == 2:
            view = split(q, q & h)
            yield q, view, total-counts[view]


def chain_charges(s, h, prefix, chosen, costs):
    for q, total, counts in costs:
        if (q & s).bit_count() < 3 or (q & h).bit_count() > 1:
            continue
        earlier, new = q & prefix, q & chosen
        if earlier.bit_count() >= 2 or new.bit_count() > 2:
            continue
        if (earlier | new).bit_count() < 2:
            continue
        if new.bit_count() == 2:
            view = split(q, new)
        elif q & h:
            view = "cycle", q & h, new
        else:
            view = split(q, earlier | new)
        yield q, view, total-counts[view]


def moves(state, full, costs):
    """Yield a choice, its two successor states and the charges made at this step."""
    if len(state) == 1:
        s, = state
        for h in submasks(s):
            if h != s:
                yield h, (h,), (s, h, s ^ h, True), cluster_charges(s, h, costs)
        return
    s, h, rest, parent = state
    prefix = full ^ (h | rest | (full ^ s if parent else 0))
    for block in submasks(rest):
        yield (block, (block,), (s, h, rest ^ block, parent),
               chain_charges(s, h, prefix, block, costs))
    if parent:
        yield (0, (0,), (s, h, rest, False),
               chain_charges(s, h, prefix, full ^ s, costs))


def observation(q, view, names):
    """Decode a view to the weighted-row input format."""
    def labels(mask):
        return [name for bit, name in names.items() if bit & mask]
    if view[0] == "split":
        return {"split": labels(view[1]) + labels(q ^ view[1])}
    _, h, opposite = view
    a, b = labels(q ^ h ^ opposite)
    return {"cycle": [names[h], a, names[opposite], b]}


def thresholds(order, optimum, names, full, costs, value):
    """Propagate minimum context costs to every occurrence of a quartet charge."""
    outside = {(full ^ bit,): 0 for bit in names}
    best = defaultdict(dict)

    def relax(table, key, val):
        if key not in table or val < table[key]:
            table[key] = val

    for state in reversed(order):
        for _, left, right, rows in moves(state, full, costs):
            rows = list(rows)
            base = outside[state] + sum(cost for _, _, cost in rows)
            a, b = optimum(left)[0], optimum(right)[0]
            relax(outside, left, base + b)
            relax(outside, right, base + a)
            for q, view, _ in rows:
                relax(best[q], view, base + a + b)
    report = []
    for q, _, _ in costs:
        if len(best[q]) != 15 or min(best[q].values()) != value:
            raise AssertionError("Missing quartet view or inconsistent minimum")
        for view, score in sorted(best[q].items()):
            report.append({**observation(q, view, names), "extra_votes": score - value})
    return report


def consensus(data, *, support=False):
    require(isinstance(data, dict), "Expected a JSON object")
    bits = taxon_bits(data.get("taxa"))
    names = {v: k for k, v in bits.items()}
    full = sum(bits.values())
    tables = frequencies(data, bits)
    if support:
        for quartet in combinations(bits.values(), 4):
            tables.setdefault(sum(quartet), Counter())
    costs = [(q, sum(c.values()), c) for q, c in tables.items()]
    order = []

    @cache
    def optimum(state):
        best = None
        for choice, left, right, charges in moves(state, full, costs):
            extra = sum(cost for _, _, cost in charges)
            candidate = extra + optimum(left)[0] + optimum(right)[0], choice
            if best is None or candidate < best:
                best = candidate
        if support:
            order.append(state)
        return best if best is not None else (0, 0)

    value, outgroup = min((optimum((full ^ bit,))[0], bit) for bit in names)
    edges, labels, hybrids = [], {}, []
    counter = 0

    def vertex():
        nonlocal counter
        counter += 1
        return str(counter)

    def emit(s, above):
        if s.bit_count() == 1:
            tip = vertex()
            labels[tip] = names[s]
            edges.append([above, tip])
            return
        h = optimum((s,))[1]
        order = [h]
        rest, parent = s ^ h, True
        while rest or parent:
            block = optimum((s, h, rest, parent))[1]
            rest ^= block
            parent = parent and bool(block)
            order.append(block)
        if len(order) == 3:
            node = vertex()
            edges.append([above, node])
            emit(h, node)
            emit(s ^ h, node)
            return
        ring = [vertex() for _ in order]
        hybrids.append(ring[0])
        for i, block in enumerate(order):
            edges.append([ring[i-1], ring[i]])
            if block:
                emit(block, ring[i])
            else:
                edges.append([above, ring[i]])

    root = vertex()
    labels[root] = names[outgroup]
    emit(full ^ outgroup, root)
    answer = {"edges": edges, "labels": labels, "hybrids": hybrids}
    graph = Network(answer, bits)
    actual = sum(total-counts[graph.view(q)] for q, total, counts in costs)
    if actual != value or not (graph.outgroups & outgroup):
        raise AssertionError("The assembled network disagrees with its traceback")
    result = {"score": value, "root_at": names[outgroup], "network": answer}
    if support:
        result["thresholds"] = thresholds(order, optimum, names, full, costs, value)
    optimum.cache_clear()
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path)
    parser.add_argument("--support", action="store_true",
                        help="report the minimum extra vote count for every quartet view")
    args = parser.parse_args()
    print(json.dumps(consensus(json.loads(args.instance.read_text()), support=args.support), indent=2))


if __name__ == "__main__":
    main()
