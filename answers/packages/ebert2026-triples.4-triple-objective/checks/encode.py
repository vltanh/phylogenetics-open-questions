"""Compile required/forbidden LCA-triple scores to weighted MaxSAT."""

import argparse
from itertools import combinations
import json
from pathlib import Path


def pair(i, j):
    return (min(i, j), max(i, j))


def canonical(triple, anchored):
    x, y, z = triple
    if anchored:
        return (x, y, z)
    return (*pair(x, y), z)


class Encoding:
    def __init__(self, n, required, forbidden, anchored=False):
        self.n = n
        self.anchored = anchored
        self.required = {canonical(t, anchored) for t in required}
        self.forbidden = {canonical(t, anchored) for t in forbidden}
        for triple in self.required | self.forbidden:
            if len(set(triple)) != 3 or any(not 0 <= x < n for x in triple):
                raise ValueError("Triples require three distinct listed leaves")
        self.pairs = list(combinations(range(n), 2))
        self.variables = 0
        self.hard = []
        self.active = {p: self.new() for p in self.pairs}
        self.member = {(p, x): self.new() for p in self.pairs for x in range(n)}
        self.compared = {}
        for p in self.pairs:
            for x in range(n):
                self.hard.append((-self.member[p, x], self.active[p]))
            for x in p:
                self.hard.append((-self.active[p], self.member[p, x]))
        for p in self.pairs:
            for q in self.pairs:
                if p == q:
                    continue
                guard = (-self.active[p], -self.member[q, p[0]], -self.member[q, p[1]])
                for x in range(n):
                    self.hard.append((*guard, -self.member[p, x], self.member[q, x]))
        self.display = {}
        for triple in sorted(self.required | self.forbidden):
            self.display[triple] = self.display_variable(triple)

    def new(self):
        self.variables += 1
        return self.variables

    def conjunction(self, literals):
        out = self.new()
        self.hard.extend((-out, lit) for lit in literals)
        self.hard.append((out, *(-lit for lit in literals)))
        return out

    def comparison(self, p, q):
        if (p, q) not in self.compared:
            self.compared[p, q] = self.conjunction((
                self.active[p], self.active[q], self.member[q, p[0]], self.member[q, p[1]]
            ))
        return self.compared[p, q]

    def display_variable(self, triple):
        x, y, z = triple
        p, q = pair(x, y), pair(x, z)
        terms = [self.comparison(p, q), -self.comparison(q, p)]
        if not self.anchored:
            r = pair(y, z)
            terms += [self.comparison(q, r), self.comparison(r, q)]
        return self.conjunction(terms)

    def cap_forbidden(self, cap):
        if not 0 <= cap:
            raise ValueError("The forbidden cap must be nonnegative")
        variables = [self.display[f] for f in sorted(self.forbidden)]
        if cap >= len(variables):
            return
        previous = []
        for i, variable in enumerate(variables, start=1):
            current = [self.new() for _ in range(min(i, cap + 1))]
            self.hard.append((-variable, current[0]))
            for offset, old in enumerate(previous):
                self.hard.append((-old, current[offset]))
                if offset + 1 < len(current):
                    self.hard.append((-variable, -old, current[offset + 1]))
            previous = current
        self.hard.append((-previous[cap],))

    def wcnf(self, penalty):
        if penalty < 0:
            raise ValueError("The penalty must be nonnegative")
        soft = [(1, self.display[r]) for r in sorted(self.required)]
        if penalty:
            soft.extend((penalty, -self.display[f]) for f in sorted(self.forbidden))
        top = 1 + sum(weight for weight, _ in soft)
        header = f"p wcnf {self.variables} {len(self.hard) + len(soft)} {top}"
        lines = [header] + [
            f"{top} {' '.join(map(str, clause))} 0" for clause in self.hard
        ] + [f"{weight} {literal} 0" for weight, literal in soft]
        return "\n".join(lines) + "\n"

    def decode(self, model):
        model = set(model)
        if not all(any((lit in model) if lit > 0 else (-lit not in model)
                       for lit in clause) for clause in self.hard):
            raise ValueError("The assignment violates a hard constraint")
        clusters = {
            p: frozenset(x for x in range(self.n) if self.member[p, x] in model)
            for p in self.pairs if self.active[p] in model
        }
        network = cluster_network(self.n, clusters)
        network["displayed_required"] = sorted(r for r in self.required if self.display[r] in model)
        network["displayed_forbidden"] = sorted(f for f in self.forbidden if self.display[f] in model)
        return network


def cluster_network(n, clusters):
    singleton = [frozenset({x}) for x in range(n)]
    universe = frozenset(range(n))
    internal = sorted(set(clusters.values()) - set(singleton) - {universe},
                      key=lambda c: (len(c), sorted(c)))
    family = singleton + internal + ([universe] if n > 1 else [])
    root = family.index(universe)
    edges = [(j, i) for j, c in enumerate(family) for i, d in enumerate(family) if d < c]
    vertices = len(family)
    for p in combinations(range(n), 2):
        if p not in clusters:
            for _ in range(2):
                edges.extend(((root, vertices), (vertices, p[0]), (vertices, p[1])))
                vertices += 1
    return {"vertices": vertices, "edges": edges, "root": root, "leaves": list(range(n))}


def anchor_dag(n, digraph, anchored):
    """Realize an acyclic relation on labels 1,…,n-1 with anchor 0."""
    from collections import deque

    if n == 1 and not digraph:
        return {"vertices": 1, "edges": [], "root": 0, "leaves": [0]}
    children = [set() for _ in range(n)]
    indegree = [0] * n
    for i, j in digraph:
        if not 1 <= i < n or not 1 <= j < n or i == j:
            raise ValueError("The digraph must use distinct non-anchor endpoints")
        children[i].add(j)
    for row in children:
        for j in row:
            indegree[j] += 1
    queue = deque(x for x in range(1, n) if indegree[x] == 0)
    order = []
    while queue:
        i = queue.popleft()
        order.append(i)
        for j in children[i]:
            indegree[j] -= 1
            if indegree[j] == 0:
                queue.append(j)
    if len(order) != n - 1:
        raise ValueError("A cyclic relation cannot be displayed on one anchor")
    if not anchored:
        network_children = [[] for _ in range(n)]
        last = 0
        for i in order:
            network_children.append([last, i])
            last = len(network_children) - 1
        root = last
        for i, j in combinations(range(1, n), 2):
            if j not in children[i] and i not in children[j]:
                for _ in range(2):
                    network_children[root].append(len(network_children))
                    network_children.append([i, j])
    else:
        network_children = [[] for _ in range(n)]
        network_children.extend([0, i] for i in range(1, n))
        for i, row in enumerate(children):
            for j in row:
                network_children[n + j - 1].append(n + i - 1)
        if n == 2:
            root = n
        else:
            root = len(network_children)
            network_children.append([n + i - 1 for i in range(1, n)])
    return {"vertices": len(network_children),
            "edges": [(i, j) for i, row in enumerate(network_children) for j in row],
            "root": root, "leaves": list(range(n))}


def rooted_anchor_optimum(scores):
    """Select the positive arcs in a maximum-weight topological order."""
    m = len(scores)
    size = 1 << m
    weights = [[0] * size for _ in range(m)]
    for j in range(m):
        for mask in range(1, size):
            bit = mask & -mask
            i = bit.bit_length() - 1
            weights[j][mask] = weights[j][mask ^ bit] + max(0, scores[i][j])
    optimum = [0] * size
    last = [-1] * size
    for mask in range(1, size):
        best = -1
        for j in range(m):
            if not mask & (1 << j):
                continue
            prior = mask ^ (1 << j)
            score = optimum[prior] + weights[j][prior]
            if score > best:
                best, last[mask] = score, j
        optimum[mask] = best
    selected = set()
    mask = size - 1
    while mask:
        j = last[mask]
        mask ^= 1 << j
        selected.update((i + 1, j + 1) for i in range(m)
                        if mask & (1 << i) and scores[i][j] > 0)
    return optimum[-1], selected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path)
    parser.add_argument("--forbidden-cap", type=int)
    parser.add_argument("--penalty", type=int)
    parser.add_argument("--decode", type=Path, help="JSON list of positive variables from a model")
    args = parser.parse_args()
    data = json.loads(args.instance.read_text())
    labels = data["leaves"]
    index = {x: i for i, x in enumerate(labels)}
    if not labels or len(index) != len(labels):
        raise ValueError("List distinct leaves")
    required = [tuple(index[x] for x in t) for t in data["required"]]
    forbidden = [tuple(index[x] for x in t) for t in data["forbidden"]]
    problem = Encoding(len(labels), required, forbidden, data.get("anchored", False))
    if args.forbidden_cap is not None:
        problem.cap_forbidden(args.forbidden_cap)
    if args.decode:
        witness = problem.decode(json.loads(args.decode.read_text()))
        witness["labels"] = labels
        print(json.dumps(witness, indent=2))
    else:
        penalty = args.penalty
        if penalty is None:
            penalty = int(args.forbidden_cap is None)
        print(problem.wcnf(penalty), end="")


if __name__ == "__main__":
    main()
