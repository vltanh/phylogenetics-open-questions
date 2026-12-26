"""Maximum-weight vertex-disjoint prescribed paths in an arbitrary tree."""

from fractions import Fraction
import json
from pathlib import Path
import sys


class Groups:
    """Disjoint sets with additive point potentials and whole-set increments."""

    def __init__(self, size):
        self.parent = list(range(size))
        self.size = [1] * size
        self.offset = [0] * size
        self.total = [0] * size

    def find(self, vertex):
        parent = self.parent[vertex]
        if parent == vertex:
            return vertex, 0
        root, to_root = self.find(parent)
        self.offset[vertex] += to_root
        self.parent[vertex] = root
        return root, self.offset[vertex]

    def merge(self, a, b):
        x, _ = self.find(a)
        y, _ = self.find(b)
        if x == y:
            return x
        if self.size[x] < self.size[y]:
            x, y = y, x
        self.parent[y] = x
        self.offset[y] = self.total[y] - self.total[x]
        self.size[x] += self.size[y]
        return x

    def value(self, vertex):
        root, offset = self.find(vertex)
        return self.total[root] + offset

    def advance(self, vertex, amount):
        root, _ = self.find(vertex)
        self.total[root] += amount


def root_tree(vertex_count, edges, root):
    if vertex_count < 1 or not 0 <= root < vertex_count:
        raise ValueError("Require at least one vertex and a valid root")
    graph = [[] for _ in range(vertex_count)]
    for a, b in edges:
        if not 0 <= a < vertex_count or not 0 <= b < vertex_count or a == b:
            raise ValueError("Invalid edge")
        graph[a].append(b)
        graph[b].append(a)
    if sum(map(len, graph)) != 2 * (vertex_count - 1):
        raise ValueError("Require a tree")
    children = [[] for _ in graph]
    parent = [None] * vertex_count
    enter = [-1] * vertex_count
    exit_time = [-1] * vertex_count
    postorder = []
    timer = 0
    stack = [(root, None, False)]
    while stack:
        vertex, previous, exiting = stack.pop()
        if exiting:
            exit_time[vertex] = timer
            postorder.append(vertex)
            continue
        if enter[vertex] != -1:
            raise ValueError("Require a connected acyclic tree")
        enter[vertex] = timer
        timer += 1
        parent[vertex] = previous
        stack.append((vertex, previous, True))
        for neighbor in graph[vertex]:
            if neighbor != previous:
                children[vertex].append(neighbor)
                stack.append((neighbor, vertex, False))
    if len(postorder) != vertex_count:
        raise ValueError("Require a connected tree")
    return children, parent, enter, exit_time, postorder


def candidate_buckets(parent, postorder, requests):
    count = len(parent)
    queries = [[] for _ in parent]
    for a, b, weight in requests:
        if not 0 <= a < count or not 0 <= b < count or a == b:
            raise ValueError("Each pair must specify two distinct input vertices")
        request = (a, b, weight)
        queries[a].append((b, request))
        queries[b].append((a, request))
    buckets = [[] for _ in parent]
    groups = Groups(count)
    representative = list(range(count))
    finished = [False] * count
    for vertex in postorder:
        finished[vertex] = True
        for other, request in queries[vertex]:
            if finished[other]:
                leader, _ = groups.find(other)
                buckets[representative[leader]].append(request)
        if parent[vertex] is not None:
            leader = groups.merge(vertex, parent[vertex])
            representative[leader] = parent[vertex]
    return buckets


def choose(vertex_count, edges, requests, root=0):
    """Return an optimal score, one attaining set of weighted pairs, and the vertex prices."""
    children, parent, enter, exit_time, postorder = root_tree(vertex_count, edges, root)
    buckets = candidate_buckets(parent, postorder, requests)
    groups = Groups(vertex_count)
    gain = [0] * vertex_count
    witness = [None] * vertex_count
    for vertex in postorder:
        for a, b, weight in buckets[vertex]:
            penalty = groups.value(a) + groups.value(b)
            improvement = weight - penalty
            if improvement > gain[vertex]:
                gain[vertex] = improvement
                witness[vertex] = (a, b, weight)
        for child in children[vertex]:
            groups.merge(vertex, child)
        groups.advance(vertex, gain[vertex])

    # Each reserved endpoint blocks its ancestral route in the subtree.
    selected = []
    stack = [(root, ())]
    while stack:
        vertex, reserved = stack.pop()
        if not reserved and witness[vertex] is not None:
            a, b, weight = witness[vertex]
            selected.append((a, b, weight))
            reserved = (a, b)
        for child in children[vertex]:
            inherited = tuple(endpoint for endpoint in reserved
                              if enter[child] <= enter[endpoint] < exit_time[child])
            stack.append((child, inherited))
    return sum(gain), selected, gain


def main(path):
    data = json.loads(Path(path).read_text())
    requests = [(a, b, Fraction(w)) for a, b, w in data["requests"]]
    score, pairs, prices = choose(data["vertices"], data["edges"], requests, data.get("root", 0))
    print(json.dumps({"score": str(score), "pairs": [[a, b, str(w)] for a, b, w in pairs],
                      "vertex_prices": list(map(str, prices))}))


if __name__ == "__main__":
    main(sys.argv[1])
