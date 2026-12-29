"""Exhaustive generation of binary normal networks without near siblings."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import cached_property, cache
from itertools import combinations, permutations, product


class Network:
    def __init__(self, n, arcs):
        self.n = n
        self.arcs = tuple(arcs)

    @cached_property
    def adj(self):
        kids, parents = {}, {}
        for a, b in self.arcs:
            kids.setdefault(a, []).append(b)
            kids.setdefault(b, [])
            parents.setdefault(b, []).append(a)
            parents.setdefault(a, [])
        if not kids:
            kids[0], parents[0] = [], []
        return kids, parents

    @cached_property
    def retics(self):
        return frozenset(u for u, parents in self.adj[1].items() if len(parents) == 2)

    @cached_property
    def desc(self):
        kids = self.adj[0]
        @cache
        def go(u):
            return frozenset(kids[u]).union(*(go(v) for v in kids[u]))
        return {a: go(a) for a in kids}

    def valid(self):
        kids, parents = self.adj
        roots = [v for v, pred in parents.items() if not pred]
        if len(roots) != 1 or set(range(self.n)) != {v for v, successors in kids.items()
                                                    if not successors}:
            return False
        root, = roots
        for v, children in kids.items():
            degrees = len(parents[v]), len(children)
            if v == root:
                if degrees != (0, 2) and not (self.n == 1 and len(kids) == 1):
                    return False
            elif degrees not in ((1, 0), (1, 2), (2, 1)):
                return False
            if children and all(w in self.retics for w in children):
                return False
        try:
            reach = self.desc
        except RecursionError:
            return False
        for r in self.retics:
            a, b = parents[r]
            if a in reach[b] or b in reach[a]:
                return False
            for a in parents[r]:
                sibling = next(v for v in kids[a] if v != r)
                if any(v in self.retics for v in kids[sibling]):
                    return False
        return True

    @cached_property
    def near_stacks(self):
        return sum(sum(v in self.retics for v in self.adj[0][self.adj[0][r][0]])
                   for r in self.retics)

    @cached_property
    def mu(self):
        kids = self.adj[0]
        @cache
        def go(u):
            if u >= 0:
                return tuple(int(i == u) for i in range(self.n))
            return tuple(map(sum, zip(*(go(v) for v in kids[u]))))
        return [go(a) for a in kids]

    def code(self, perm):
        return tuple(sorted(tuple(row[i] for i in perm) for row in self.mu))

    @cached_property
    def unlabelled_code(self):
        invariants = [tuple(sorted(row[i] for row in self.mu)) for i in range(self.n)]
        return min(self.code(perm) for perm in ordered_perms(invariants))

    @cached_property
    def triples(self):
        kids, parents = self.adj
        root, = (u for u, p in parents.items() if not p)
        result = set()
        retics = tuple(self.retics)
        for choices in product(range(2), repeat=len(retics)):
            incoming = {r: parents[r][i] for r, i in zip(retics, choices)}
            clusters = []
            def plot(u):
                mask = (1 << u) if u >= 0 else 0
                for v in kids[u]:
                    if v not in incoming or incoming[v] == u:
                        mask |= plot(v)
                clusters.append(mask)
                return mask
            plot(root)
            for a, b, c in combinations(range(self.n), 3):
                A, B, C = 1 << a, 1 << b, 1 << c
                for x, y, z, X, Y in ((a, b, c, A, B), (a, c, b, A, C), (b, c, a, B, C)):
                    if any(mask & (A | B | C) == X | Y for mask in clusters):
                        result.add((x, y, z))
        return result

    def augment(self):
        n = self.n
        low = min(self.adj[0]) - 1
        if n == 1:
            yield Network(2, [(low, 0), (low, 1)])
            return
        for e in self.arcs:
            a, b = e
            if b < 0:
                continue
            subset = [other for other in self.arcs if other != e]
            yield Network(n + 1, subset + [(a, low), (low, b), (low, n)])
            for f in subset:
                c, d = f
                if d in self.retics:
                    continue
                h, g = low - 1, low - 2
                yield Network(n + 1, [other for other in subset if other != f] +
                              [(a, low), (low, b), (c, h), (h, d), (low, g), (h, g), (g, n)])


def ordered_perms(invariants):
    groups = defaultdict(list)
    for i, inv in enumerate(invariants):
        groups[inv].append(i)
    for orders in product(*(permutations(groups[k]) for k in sorted(groups))):
        yield sum(orders, ())


def triple_code(net):
    labels = range(net.n)
    R = net.triples
    invariant = [(sum(i == c for a, b, c in R), sum(i in (a, b) for a, b, c in R))
                 for i in labels]
    least, reps = None, []
    for perm in ordered_perms(invariant):
        inverse = [perm.index(i) for i in labels]
        key = tuple(sorted((*sorted((inverse[a], inverse[b])), inverse[c]) for a, b, c in R))
        if least is None or key < least:
            least, reps = key, [perm]
        elif key == least:
            reps.append(perm)
    return least, reps


def search(max_n):
    layer = [Network(1, ())]
    print("leaves shapes by-reticulation-count shapes-with-near-stacks", flush=True)
    for n in range(2, max_n + 1):
        found = {}
        for net in layer:
            for trial in net.augment():
                if trial.valid():
                    found[trial.unlabelled_code] = trial
        layer = list(found.values())
        summary = (n, len(layer), tuple(sorted(Counter(len(net.retics) for net in layer).items())),
                   sum(net.near_stacks > 0 for net in layer))
        print(*summary, flush=True)
        signatures = {}
        for net in layer:
            signature, reps = triple_code(net)
            for perm in reps:
                code = net.code(perm)
                if signature in signatures:
                    other, other_perm, other_code = signatures[signature]
                    if other_code != code:
                        raise AssertionError(("triple collision", n, other.arcs, other_perm,
                                              net.arcs, perm))
                else:
                    signatures[signature] = (net, perm, code)
        yield summary


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=8)
    args = parser.parse_args()
    for _ in search(args.through):
        pass
