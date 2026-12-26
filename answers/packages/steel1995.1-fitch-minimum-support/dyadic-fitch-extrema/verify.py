"""Independent literal character enumeration and integer profile checks."""
from functools import cache
from itertools import product
from math import log, sqrt


@cache
def shapes(n):
    """Mirrored unlabelled rooted binary shapes are represented once."""
    if n == 1:
        return ("x",)
    out = []
    for m in range(1, n // 2 + 1):
        left = shapes(m)
        right = shapes(n - m)
        out.extend((l, r) for i, l in enumerate(left)
                   for r in (right[i:] if 2 * m == n else right))
    return tuple(out)


def literal_message(tree, labels):
    if tree == "x":
        return 1 << next(labels)
    left = literal_message(tree[0], labels)
    right = literal_message(tree[1], labels)
    return (left & right) or (left | right)


def join(left, right):
    x, y = left
    u, v = right
    return min(x + v, y + u), min(x, u, y + v)


@cache
def profile(tree):
    return (1, 1) if tree == "x" else join(profile(tree[0]), profile(tree[1]))


def perfect(h):
    return "x" if h == 0 else (perfect(h - 1), perfect(h - 1))


def verify(literal_order=10, all_orders=512):
    fib = [0, 1]
    for _ in range(all_orders.bit_length() + 5):
        fib.append(sum(fib[-2:]))
    ns = nc = 0
    for n in range(1, literal_order + 1):
        for tree in shapes(n):
            ns += 1
            cost1 = cost2 = n + 1
            for labels in product((0, 1), repeat=n):
                nc += 1
                root = literal_message(tree, iter(labels))
                count = sum(labels)
                if root == 2:
                    cost1 = min(cost1, count)
                if root & 2:
                    cost2 = min(cost2, count)
            assert profile(tree) == (cost1, cost2)
        if n & (n - 1) == 0:
            h = n.bit_length() - 1
            maxima = [t for t in shapes(n) if profile(t)[0] == fib[h + 2]]
            assert maxima == [perfect(h)]
    print(f"Literal Fitch sets: {ns} unlabelled shapes and {nc} binary characters through n={literal_order}.")

    frontier = [(), ((1, 1),)]
    best = [0, 1]
    phi = (1 + sqrt(5)) / 2
    alpha = log(phi, 2)
    constant = phi**2 / sqrt(5)
    for n in range(2, all_orders + 1):
        candidates = {join(p, q) for m in range(1, n // 2 + 1)
                      for p in frontier[m] for q in frontier[n - m]}
        # join is monotone in all four coordinates.
        maximum_y = 0
        pareto = []
        for p in sorted(candidates, reverse=True):
            if p[1] > maximum_y:
                pareto.append(p)
                maximum_y = p[1]
        frontier.append(tuple(pareto))
        best.append(pareto[0][0])
        h = n.bit_length() - 1
        for x, y in candidates:
            for j in range(h + 3):
                power = 1 << j
                assert power * x <= power * fib[j] + n * fib[j + 1]
                assert power * (x + y) <= power * fib[j + 1] + n * fib[j + 2]
        if n == 1 << h:
            assert best[n] == fib[h + 2]
        assert best[n] <= constant * n**alpha + 1 / sqrt(5) + 1e-12
    ray = [(3 << j, best[3 << j]) for j in range(all_orders.bit_length()) if 3 << j <= all_orders]
    print(f"Exhaustive nondominated profiles through n={all_orders}; all envelope checks passed.")
    print(f"Eight-leaf power-of-two extremum {best[8]}; non-power ray {ray}.")
    print(f"Power-of-two constant {constant:.8f}; upper constant for the three-leaf ray "
          f"{constant * (phi + phi**2)/(2 * 3**alpha):.8f} after normalizing by n^alpha.")


if __name__ == "__main__":
    verify()
