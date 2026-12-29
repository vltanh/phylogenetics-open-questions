"""Contour dynamic program for shallow unweighted disk fillings.

A retained interval stores one explicit witness. Recomputing its summary from
that witness avoids max-plus arithmetic in the implementation.
"""

from collections import defaultdict
from dataclasses import dataclass

from fillings import Patch, hops


@dataclass(frozen=True)
class Fragment:
    root: int
    depth: int
    word: str
    triangles: tuple

    def concatenate(self, right):
        split = len(self.word)
        triangles = tuple(tuple(i + split for i in face) for face in right.triangles)
        outer = (0, split, split + len(right.word))
        return Fragment(self.root, self.depth, self.word + right.word,
                        self.triangles + triangles + (outer,))


def graph_data(fragment, n):
    """Identify the two traversals of each tree edge, retaining exposed stacks."""
    i = fragment.root
    stack = [i, *range(n, n + fragment.depth)]
    first = tuple(stack)
    graph = defaultdict(set)
    labels = [stack[-1]]
    next_new = n + fragment.depth

    def link(a, b):
        graph[a].add(b)
        graph[b].add(a)

    for a, b in zip(first, first[1:]):
        link(a, b)

    for step in fragment.word:
        if step == "(":
            stack.append(next_new)
            next_new += 1
        elif step == ")":
            stack.pop()
        else:
            stack[0] += 1
        link(labels[-1], stack[-1])
        labels.append(stack[-1])
    faces = []
    for a, b, c in fragment.triangles:
        x, y, z = labels[a], labels[b], labels[c]
        if x == z or z in graph[x]:
            return None
        link(x, z)
        faces.append((x, y, z))
    return graph, first, tuple(stack), tuple(faces)


def signature(fragment, need):
    n = len(need)
    result = graph_data(fragment, n)
    if result is None:
        return None
    graph, first, last, faces = result
    i, j = first[0], last[0]
    ports = first + last[::-1]
    covered = range(i, j)
    outside = [*range(j, n), *range(i)]
    d = {a: hops(graph, a) for a in {*ports, *covered}}
    for stack in (first, last):
        if d[stack[0]][stack[-1]] != len(stack) - 1:
            return None
    if any(d[a][b] < need[a][b] for a in covered for b in range(a + 1, j + 1)):
        return None
    exposed = tuple(d[x][y] for x in ports for y in ports)
    if i == j:
        profile = guard = ()
    else:
        profile = tuple(max(need[a][b] - d[x][a] for a in covered)
                        for x in ports for b in outside)
        guard = tuple(max(need[a][b] - d[x][a] - d[y][b] for a in covered for b in covered)
                      for x in ports for y in ports)
    ends = (i, len(first) - 1), (j, len(last) - 1)
    return ends, exposed, profile, guard


def shallow(need, cap=None):
    n = len(need)
    if n < 3:
        raise ValueError("At least three gaps are required")
    h = max(map(max, need)) // 2
    if cap is None:
        cap = 1 + n * h
    ending = defaultdict(list)
    starting = defaultdict(list)
    memo = {}

    def offer(f):
        state = signature(f, need)
        if state is None or state in memo:
            return
        memo[state] = f
        (i, u), (j, v) = state[0]
        if (i, u, j, v) == (0, 0, n - 1, 0):
            # The only outside label is the final root, at the final port.
            if state[2][-1] <= 0:
                return Patch(n, graph_data(f, n)[3])
        q = len(f.word)
        ending[q].append(((j, v), f))
        starting[q, i, u].append((j, v, f))

    for i in range(n):
        if i < n - 1:
            offer(Fragment(i, 0, ".", ()))
        for t in range(h):
            offer(Fragment(i, t, "(", ()))
            offer(Fragment(i, t + 1, ")", ()))
    for size in range(2, n + 2 * cap):
        for split in range(1, size):
            for (i, u), left in ending[split]:
                for target, height, right in starting[size - split, i, u]:
                    if need[left.root][target] > left.depth + height + 1:
                        continue
                    result = offer(left.concatenate(right))
                    if result is not None:
                        return result
    return None
