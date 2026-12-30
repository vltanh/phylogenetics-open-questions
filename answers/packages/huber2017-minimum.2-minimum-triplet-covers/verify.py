"""Compare the recurrence with direct enumeration of supporting triples."""

from functools import cache
from itertools import combinations, product
from math import comb

from count import Tree, cover_count


@cache
def rooted_shapes(n):
    if n == 1:
        return ("*",)
    return tuple(
        f"({a}{b})"
        for size in range(1, n // 2 + 1)
        for a in rooted_shapes(size)
        for b in rooted_shapes(n - size)
        if size < n - size or a <= b
    )


def label_shape(tokens):
    labels = iter(map(str, range(len(tokens))))
    tokens = iter(tokens)

    def read(token):
        if token == "*":
            return next(labels)
        children = []
        for token in tokens:
            if token == ")":
                break
            children.append(read(token))
        return children

    return read(next(tokens))


def unrooted_shapes(n):
    """Generate all three-branch rootings, quotienting by unlabelled isomorphism."""
    seen = set()
    for a in range(1, n // 3 + 1):
        for b in range(a, (n - a) // 2 + 1):
            sizes = (a, b, n - a - b)
            for branches in product(*(rooted_shapes(s) for s in sizes)):
                if any(sizes[i] == sizes[i+1] and branches[i] > branches[i+1]
                       for i in (0, 1)):
                    continue
                tree = Tree(label_shape("(" + "".join(branches) + ")"))

                def view(vertex, parent):
                    children = sorted(view(c, vertex) for c in tree.graph[vertex]
                                      if c != parent)
                    return "(" + "".join(children) + ")" if children else "*"

                key = min(view(v, None) for v in range(len(tree.graph))
                          if len(tree.graph[v]) == 3)
                if key not in seen:
                    seen.add(key)
                    yield tree


def witness_rows(tree):
    """Find supporting triangles by removing each internal vertex in turn."""
    n = len(tree.vertices)
    edge_bit = {
        tuple(sorted(edge)): 1 << i
        for i, edge in enumerate(combinations(tree.vertices, 2))
    }
    leaves = set(tree.vertices)
    supports = []
    for vertex, neighbors in enumerate(tree.graph):
        if vertex in leaves:
            continue
        parts = []
        for first in neighbors:
            stack = [(first, vertex)]
            part = []
            while stack:
                v, parent = stack.pop()
                if v in leaves:
                    part.append(v)
                stack.extend((w, v) for w in tree.graph[v] if w != parent)
            parts.append(part)
        supports.append([
            sum(edge_bit[tuple(sorted(edge))] for edge in combinations(triple, 2))
            for triple in product(*parts)
        ])
    return supports


def direct_count(tree):
    """Choose one witness per interior vertex and deduplicate the pair sets."""
    minimum = 2*len(tree.vertices) - 3
    supports = sorted(witness_rows(tree), key=len)
    accepted = set()

    def choose(index, union):
        if union.bit_count() > minimum:
            return
        if index == len(supports):
            if union.bit_count() == minimum:
                accepted.add(union)
            return
        for triangle in supports[index]:
            choose(index + 1, union | triangle)

    choose(0, 0)
    return len(accepted)


def check_distribution(tree):
    """Compare the signed formula at all sizes with every subset of pairs."""
    rows = witness_rows(tree)
    pairs = comb(len(tree.vertices), 2)
    direct = [0] * (pairs + 1)
    for subset in range(1 << pairs):
        if all(any(subset & w == w for w in row) for row in rows):
            direct[subset.bit_count()] += 1

    # Expand one row at a time, collecting equal unions and their signs.
    terms = {0: 1}
    for row in rows:
        local = {}
        for witness in row:
            updated = local.copy()
            updated[witness] = updated.get(witness, 0) + 1
            for support, value in local.items():
                key = support | witness
                updated[key] = updated.get(key, 0) - value
            local = updated
        merged = {}
        for old, coefficient in terms.items():
            for support, value in local.items():
                key = old | support
                merged[key] = merged.get(key, 0) + coefficient * value
        terms = {key: value for key, value in merged.items() if value}
    signed = [
        sum(c * comb(pairs - u.bit_count(), k - u.bit_count())
            for u, c in terms.items() if u.bit_count() <= k)
        for k in range(pairs + 1)
    ]
    assert signed == direct


if __name__ == "__main__":
    for n, shape_count in zip(range(3, 10), (1, 1, 1, 2, 2, 4, 6)):
        answers = []
        for shape in unrooted_shapes(n):
            if n <= 6:
                check_distribution(shape)
            expected = direct_count(shape)
            result = cover_count(shape)
            if result != expected:
                raise AssertionError((n, expected, result))
            answers.append(result)
        assert len(answers) == shape_count
        print(f"n={n}: {', '.join(map(str, sorted(answers)))}")
