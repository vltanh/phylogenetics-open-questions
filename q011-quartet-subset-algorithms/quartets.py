"""Exact maximum quartet scores, with rooted binary witnesses on an arbitrary root edge."""
from collections import defaultdict
from itertools import combinations, product


def subsets(mask):
    current = mask
    while True:
        yield current
        if not current:
            return
        current = (current - 1) & mask


def compile_votes(n, votes):
    """A row (a,b,c,d,w) requests ab|cd. Aggregate repeated or conflicting observations."""
    weights = defaultdict(lambda: [0, 0, 0])
    for a, b, c, d, w in votes:
        q = tuple(sorted((a, b, c, d)))
        if q[0] < 0 or q[-1] >= n or len(set(q)) != 4:
            raise ValueError("quartets must use four distinct labels in range(n)")
        pair = (a, b) if q[0] in (a, b) else (c, d)
        partner = next(v for v in pair if v != q[0])
        weights[q][q.index(partner) - 1] += w
    return list(weights.items())


def local(weights, colors):
    """An internal branch vertex has a 2+1+1 split of four labels or contributes zero."""
    if len(set(colors)) != 3:
        return 0
    for idx, partner in enumerate((1, 2, 3)):
        remaining = [j for j in (1, 2, 3) if j != partner]
        if colors[0] == colors[partner] or colors[remaining[0]] == colors[remaining[1]]:
            return weights[idx]
    raise AssertionError("a three-color assignment on four labels has a repeated pair")


def branch_cost(data, left, right):
    return sum(local(w, [0 if left & (1 << x) else 1 if right & (1 << x) else 2 for x in q])
               for q, w in data)


def coefficients(data, parent):
    """Boolean multilinear coefficients when outside-parent taxa have color 2."""
    poly = defaultdict(int)
    for q, w in data:
        inside = [i for i, x in enumerate(q) if parent & (1 << x)]
        values = []
        masks = []
        for assignment in range(1 << len(inside)):
            colors = [2] * 4
            chosen = 0
            for j, pos in enumerate(inside):
                if assignment & (1 << j):
                    colors[pos] = 0
                    chosen |= 1 << q[pos]
                else:
                    colors[pos] = 1
            values.append(local(w, colors))
            masks.append(chosen)
        for j in range(len(inside)):
            for mask in range(len(values)):
                if mask & (1 << j):
                    values[mask] -= values[mask ^ (1 << j)]
        for mask, coefficient in zip(masks, values):
            if coefficient:
                poly[mask] += coefficient
    return poly


def evaluate(poly, variables, chosen=0):
    """Evaluate all Boolean assignments in total O(2^k) for fixed degree."""
    if not variables:
        yield chosen, poly.get(0, 0)
        return
    bit = variables & -variables
    zero, one = {}, defaultdict(int)
    for mask, coefficient in poly.items():
        if not mask & bit:
            zero[mask] = coefficient
        one[mask & ~bit] += coefficient
    yield from evaluate(zero, variables ^ bit, chosen)
    yield from evaluate(one, variables ^ bit, chosen | bit)


def solve(n, votes):
    """Unrestricted O(m+3^n) scalar operations after indexing labels, including traceback."""
    if n < 1:
        raise ValueError("at least one taxon is required")
    data = compile_votes(n, votes)
    full = (1 << n) - 1
    scores = [None] * (full + 1)
    choices = [None] * (full + 1)
    for parent in range(1, full + 1):
        if parent & (parent - 1) == 0:
            scores[parent] = 0
            continue
        best = None
        for left, cost in evaluate(coefficients(data, parent), parent):
            right = parent ^ left
            if not left or not right:
                continue
            value = scores[left] + scores[right] + cost
            if best is None or value > best:
                best, choices[parent] = value, left
        scores[parent] = best

    def trace(parent):
        if choices[parent] is None:
            return parent.bit_length() - 1
        left = choices[parent]
        return trace(left), trace(parent ^ left)

    return scores[full] / 2 if not isinstance(scores[full], int) else scores[full] // 2, trace(full)


def max_convolution(f, g, k):
    """Exact bounded-integer max-plus convolution using ranked zeta and Möbius transforms."""
    size = 1 << k
    if all(x is None for x in f) or all(x is None for x in g):
        return [None] * size
    offset_f = min(x for x in f if x is not None)
    offset_g = min(x for x in g if x is not None)
    width = k + 1  # base 2^width exceeds the total number of bipartition witnesses

    def zeta(table, inverse=False):
        for bit in (1 << j for j in range(k)):
            for mask in range(size):
                if mask & bit:
                    for row in table:
                        row[mask] += (-1 if inverse else 1) * row[mask ^ bit]

    def encode(a, low):
        out = [[0] * size for _ in range(k + 1)]
        for mask, value in enumerate(a):
            if value is not None:
                out[mask.bit_count()][mask] = 1 << (width * (value - low))
        zeta(out)
        return out

    zf, zg = encode(f, offset_f), encode(g, offset_g)
    h = [[0] * size for _ in range(k + 1)]
    for mask in range(size):
        for r in range(k + 1):
            h[r][mask] = sum(zf[t][mask] * zg[r - t][mask] for t in range(r + 1))
    zeta(h, inverse=True)
    answer = []
    for mask in range(size):
        encoded = h[mask.bit_count()][mask]
        answer.append((encoded.bit_length() - 1) // width + offset_f + offset_g if encoded else None)
    return answer


def class_tables(data, free, fixed_colors):
    """Write twice the local quartet bonus as a sum of three single-color class functions."""
    k = len(free)
    index = {v: i for i, v in enumerate(free)}
    unary = [[0] * k for _ in range(3)]
    within = [defaultdict(int) for _ in range(3)]
    constant = 0
    for q, weights in data:
        vars_ = [v for v in q if v in index]
        if len(vars_) > 2:
            raise ValueError("a quartet contains more than two free labels")
        def score(assignment):
            colors = fixed_colors | dict(zip(vars_, assignment))
            return local(weights, [colors[v] for v in q])
        if not vars_:
            constant += 2 * score(())
        elif len(vars_) == 1:
            for i in range(3):
                unary[i][index[vars_[0]]] += 2 * score((i,))
        else:
            x, y = sorted(index[v] for v in vars_)
            p = [[score((i, j)) for j in range(3)] for i in range(3)]
            if any(p[i][j] != p[j][i] for i in range(3) for j in range(i)):
                raise ValueError("the conditioned two-taxon kernel is asymmetric")
            for i in range(3):
                j, z = (i + 1) % 3, (i + 2) % 3
                u = p[i][j] + p[i][z] - p[j][z]
                unary[i][x] += u
                unary[i][y] += u
                within[i][x, y] += 2 * (p[i][i] - u)
    tables = [[0] * (1 << k) for _ in range(3)]
    for i in range(3):
        for mask in range(1, 1 << k):
            bit = mask & -mask
            x = bit.bit_length() - 1
            rest = mask ^ bit
            tables[i][mask] = tables[i][rest] + unary[i][x] + sum(
                within[i].get((x, y), 0) for y in range(x + 1, k) if rest & (1 << y))
    return constant, tables


def conflict_edges(n, votes):
    """Two labels conflict if a support assigns unequal weights to their crossed resolutions."""
    edges = set()
    for q, weights in compile_votes(n, votes):
        for pair in combinations(q, 2):
            same_side = pair if q[0] in pair else tuple(x for x in q if x not in pair)
            partner = next(x for x in same_side if x != q[0])
            crossed = [w for j, w in enumerate(weights, 1) if q[j] != partner]
            if crossed[0] != crossed[1]:
                edges.add(pair)
    return sorted(edges)


def sparse_core(n, votes):
    """Greedy minimum-degree independent set with its Caro–Wei guarantee."""
    edges = conflict_edges(n, votes)
    neighbors = {v: set() for v in range(n)}
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    available = set(range(n))
    free = set()
    while available:
        v = min(available, key=lambda x: (len(neighbors[x] & available), x))
        free.add(v)
        available.difference_update(neighbors[v] | {v})
    return tuple(v for v in range(n) if v not in free)


def find_core(n, votes, budget):
    """Find a conflict-graph vertex cover of at most budget taxa, or return None."""
    if budget < 0:
        return None
    edges = conflict_edges(n, votes)

    def search(chosen):
        edge = next((e for e in edges if chosen.isdisjoint(e)), None)
        if edge is None:
            return tuple(sorted(chosen))
        if len(chosen) == budget:
            return None
        for x in edge:
            result = search(chosen | {x})
            if result is not None:
                return result
        return None

    return search(set())


def solve_conditioned(n, votes, fixed):
    """Accelerated integer-weight DP, with a supplied core of conditioned taxa."""
    if n < 1:
        raise ValueError("at least one taxon is required")
    data = compile_votes(n, votes)
    if any(not isinstance(w, int) for _, weights in data for w in weights):
        raise ValueError("ranked convolution requires integer weights")
    baseline = sum(min(w) for _, w in data)
    data = [(q, [x - min(w) for x in w]) for q, w in data if min(w) != max(w)]
    fixed = tuple(sorted(set(fixed)))
    if any(x < 0 or x >= n for x in fixed):
        raise ValueError("invalid fixed taxon")
    free = [v for v in range(n) if v not in fixed]
    k = len(free)
    packed = [sum(1 << v for j, v in enumerate(free) if mask & (1 << j)) for mask in range(1 << k)]
    lowfull, full = (1 << k) - 1, (1 << n) - 1
    dp = [None] * (full + 1)
    for v in range(n):
        dp[1 << v] = 0
    for order in range(2, n + 1):
        for assignment in product(range(3), repeat=len(fixed)):
            fixed_colors = dict(zip(fixed, assignment))
            a, b = [sum(1 << v for v in fixed if fixed_colors[v] == color) for color in (0, 1)]
            fixed_order = a.bit_count() + b.bit_count()
            wanted = order - fixed_order
            if not 0 <= wanted <= k:
                continue
            constant, (left, right, outside) = class_tables(data, free, fixed_colors)
            def entries(fixed_side, costs):
                out = []
                for mask, expanded in enumerate(packed):
                    part = fixed_side | expanded
                    out.append(dp[part] + costs[mask]
                               if 0 < part.bit_count() < order and dp[part] is not None else None)
                return out
            conv = max_convolution(entries(a, left), entries(b, right), k)
            for mask, score in enumerate(conv):
                if mask.bit_count() != wanted or score is None:
                    continue
                parent = a | b | packed[mask]
                value = score + constant + outside[lowfull ^ mask]
                if dp[parent] is None or value > dp[parent]:
                    dp[parent] = value

    def trace(s):
        if s.bit_count() == 1:
            return s.bit_length() - 1
        for a in subsets(s):
            b = s ^ a
            if a and b and dp[a] + dp[b] + 2 * branch_cost(data, a, b) == dp[s]:
                return trace(a), trace(b)
        raise AssertionError("missing optimal bipartition")
    return baseline + dp[full] // 4, trace(full)
