"""Exact weighted Maximum Quartet Consistency above the random-tree baseline.

Input JSON: {"taxa":["a","b","c","d"],"rows":[["a","b","c","d",2]],"k":1}.
A row lists ab|cd and its integer weight. Output trees are nested
JSON lists with strings at their leaves. Their root is suppressed when unrooting.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import permutations
import json
import sys

MATCH = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
PERMS = tuple(permutations(range(4)))


def normalize(taxa, rows):
    index = {name: i for i, name in enumerate(taxa)}
    if len(index) != len(taxa) or len(taxa) < 4 or any(not isinstance(x, str) for x in taxa):
        raise ValueError("supply at least four distinct string labels")
    raw = {}
    for a, b, c, d, w in rows:
        q = tuple(sorted(index[x] for x in (a, b, c, d)))
        if len(set(q)) != 4 or type(w) is not int:
            raise ValueError("each row needs four distinct labels and an integer weight")
        pair = {index[a], index[b]}
        i = next(i for i, m in enumerate(MATCH)
                 if any({q[j], q[h]} == pair for j, h in m))
        raw.setdefault(q, [0, 0, 0])[i] += w
    reduced = {}
    offset = 0
    for q, weights in raw.items():
        low = min(weights)
        offset += low
        if max(weights) > low:
            reduced[q] = tuple(w - low for w in weights)
    return reduced, offset


def polynomial(data):
    """Walsh coefficients of 48 times the centered color-conditioned score."""
    coeff = Counter()
    energy = 0
    for q, w in data.items():
        for weight, ((i, j), (h, l)) in zip(w, MATCH):
            delta = 3 * weight - sum(w)
            energy += delta * delta
            for a in (1, 2, 3):
                left = (a << (2*q[i])) | (a << (2*q[j]))
                right = (a << (2*q[h])) | (a << (2*q[l]))
                coeff[left] += 3 * delta
                coeff[right] += 3 * delta
                for b in (1, 2, 3):
                    if a != b:
                        coeff[left | (b << (2*q[h])) | (b << (2*q[l]))] -= delta
    return {x: y for x, y in coeff.items() if y}, energy


def reduce_mask(mask, basis):
    rep = 0
    for pivot in sorted(basis, reverse=True):
        if mask & (1 << pivot):
            row, combination = basis[pivot]
            mask ^= row
            rep ^= combination
    return mask, rep


def basis_of(columns):
    basis = {}
    independent = []
    for column in columns:
        rest, rep = reduce_mask(column, basis)
        if rest:
            rep ^= 1 << len(independent)
            basis[rest.bit_length()-1] = (rest, rep)
            independent.append(column)
    return basis, independent


def rank_coloring(coeff, target=None):
    """Construct an induced independent family, then condition on its signs."""
    basis, independent = basis_of(coeff)
    if target is None:
        target = 0
        for p in sorted(basis, reverse=True):
            if not (target >> p) & 1:
                target ^= basis[p][0]
    rest, rep = reduce_mask(target, basis)
    if rest:
        raise ValueError("the target must be in the span of the quartet masks")
    family = [v for i, v in enumerate(independent) if (rep >> i) & 1]
    while True:
        local, _ = basis_of(family)
        selected = set(family)
        for column in coeff:
            if column in selected:
                continue
            rest, subset = reduce_mask(column, local)
            if rest == 0:
                family = [v for i, v in enumerate(family) if not (subset >> i) & 1]
                family.append(column)
                break
        else:
            break
    signs = sum((coeff[c] < 0) << i for i, c in enumerate(family))
    rows = {p: (v, (h & signs).bit_count() % 2) for p, (v, h) in local.items()}

    def expectation():
        out = 0
        for col, value in coeff.items():
            rest, s = reduce_mask(col, rows)
            if not rest:
                out += -value if s else value
        return out

    dimension = max(coeff).bit_length()
    for p in range(dimension):
        if p not in rows:
            rows[p] = (1 << p, 0)
            plus = expectation()
            rows[p] = (1 << p, 1)
            if plus >= expectation():
                rows[p] = (1 << p, 0)
    assignment = 0
    for p in sorted(rows):
        row, rhs = rows[p]
        bit = rhs ^ ((row & assignment).bit_count() % 2)
        assignment |= bit << p
    return assignment


def project_roles(coeff, n):
    """Keep one bit per taxon, greedily maximizing expected surviving energy."""
    # Terms using both bits at a single taxon can never survive.
    odd = sum(1 << (2*i) for i in range(n))
    terms = {m: a for m, a in coeff.items() if not (m & (m >> 1) & odd)}
    chosen = 0
    for i in range(n):
        def possible(bit):
            forbidden = 1 << (2*i + 1-bit)
            return sum(Fraction(a*a, 1 << (m >> (2*i+2)).bit_count())
                       for m, a in terms.items() if not m & forbidden)
        bit = int(possible(1) > possible(0))
        chosen |= 1 << (2*i+bit)
        forbidden = 1 << (2*i+1-bit)
        terms = {m: a for m, a in terms.items() if not m & forbidden}
    return chosen, terms


def product(left, right):
    result = Counter()
    for a, x in left.items():
        for b, y in right.items():
            result[a ^ b] += x*y
    return {m: w for m, w in result.items() if w}


def fix(poly, bit, negative):
    merged = Counter()
    for m, w in poly.items():
        merged[m & ~bit] += -w if negative and m & bit else w
    return {m: w for m, w in merged.items() if w}


def greedy_mean(poly, bits):
    assignment = 0
    for bit in bits:
        negative = poly.get(bit, 0) < 0
        if negative:
            assignment |= bit
        poly = fix(poly, bit, negative)
    return assignment


def energy_coloring(coeff, n, threshold):
    keep, projected = project_roles(coeff, n)
    variance = sum(a*a for a in projected.values())
    # A positive value of (P-t)(tP+variance)^2 certifies P>t.
    linear = {m: threshold*a for m, a in projected.items()}
    linear[0] = variance
    centered = dict(projected)
    centered[0] = -threshold
    test = product(centered, product(linear, linear))
    if test.get(0, 0) <= 0:
        raise ArithmeticError("moment certificate has nonpositive mean")
    bits = [1 << i for i in range(2*n)]
    kept = greedy_mean(test, (b for b in bits if keep & b))
    for b in bits:
        if keep & b:
            coeff = fix(coeff, b, bool(kept & b))
    return kept | greedy_mean(coeff, (b for b in bits if not keep & b))


def comb(items):
    items = iter(items)
    tree = next(items)
    for item in items:
        tree = (tree, item)
    return tree


def glue(trees, i):
    def side(pair):
        occupied = [trees[p] for p in pair if trees[p] is not None]
        return comb(occupied) if occupied else None
    sides = [side(pair) for pair in MATCH[i]]
    return comb(s for s in sides if s is not None)


def displayed(tree, q):
    """Four-point test on the unweighted tree, allowing a degree-two root."""
    paths = {}
    wanted = set(q)
    stack = [(tree, ())]
    while stack and len(paths) < 4:
        node, path = stack.pop()
        if isinstance(node, tuple):
            stack.extend(((node[0], path + (0,)), (node[1], path + (1,))))
        elif node in wanted:
            paths[node] = path
    def dist(i, j):
        x, y = paths[q[i]], paths[q[j]]
        common = next((h for h, (u,v) in enumerate(zip(x,y)) if u != v), min(len(x),len(y)))
        return len(x) + len(y) - 2*common
    return min(range(3), key=lambda i: sum(dist(a,b) for a,b in MATCH[i]))


def lift_coloring(colors, data):
    """Choose scaffold and within-bin caterpillar orders by conditional expectation."""
    n = len(colors)
    bins = [[i for i in range(n) if colors[i] == c] for c in range(4)]
    order = {}

    @lru_cache(None)
    def probabilities(scaffold, pattern, prefix):
        counts = [0, 0, 0]
        for perm in PERMS:
            rank = {v: i for i, v in enumerate(prefix)}
            rank.update({v: 4+t for t, v in enumerate(perm) if v not in rank})
            parts = []
            for c in range(4):
                leaves = sorted((v for v in range(4) if pattern[v] == c), key=rank.get)
                parts.append(comb(leaves) if leaves else None)
            counts[displayed(glue(parts, scaffold), (0, 1, 2, 3))] += 1
        return counts

    def local(q, scaffold, extra=None):
        prefix = sorted((j for j in range(4) if q[j] in order), key=lambda j: order[q[j]])
        if extra is not None:
            prefix.append(q.index(extra))
        counts = probabilities(scaffold, tuple(colors[v] for v in q), tuple(prefix))
        return sum(a*b for a, b in zip(counts, data[q]))

    scaffold = max(range(3), key=lambda i: sum(local(q, i) for q in data))
    incident = [[] for _ in colors]
    for q in data:
        for v in q:
            incident[v].append(q)
    for group in bins:
        remaining = set(group)
        while remaining:
            def gain(v):
                return sum(local(q, scaffold, v) - local(q, scaffold) for q in incident[v])
            best = max(sorted(remaining), key=gain)
            order[best] = len(order)
            remaining.remove(best)
    parts = [comb(sorted(g, key=order.get)) if g else None for g in bins]
    return glue(parts, scaffold)


def exact_tree(n, data):
    """Root at taxon 0. Score the two branching vertices of each displayed quartet."""
    all_taxa = (1 << n)-1
    rows = [((1 << q[i]) | (1 << q[j]), (1 << q[h]) | (1 << q[l]), w)
            for q, weights in data.items()
            for ((i,j),(h,l)), w in zip(MATCH, weights) if w]
    def anchor(a, b, outside):
        parts = (a, b, outside)
        def counts(pair, other):
            return any(pair & p == pair and all(other & r for r in parts if r != p)
                       for p in parts)
        return sum(w for pair, other, w in rows if counts(pair, other) or counts(other, pair))
    @lru_cache(None)
    def dp(s):
        if s & (s-1) == 0:
            return 0, s.bit_length()-1
        a = (s-1) & s
        best = -1
        while a:
            b = s ^ a
            if a < b:
                va, ta = dp(a)
                vb, tb = dp(b)
                value = va + vb + anchor(a, b, all_taxa ^ s)
                if value > best:
                    best, tree = value, (ta,tb)
            a = (a-1) & s
        return best, tree
    twice, tree = dp(all_taxa ^ 1)
    assert twice % 2 == 0
    return twice//2, (0, tree)


def solve(taxa, rows, k):
    if type(k) is not int or k < 0:
        raise ValueError("k must be a nonnegative integer")
    reduced, offset = normalize(taxa, rows)
    active = sorted({v for q in reduced for v in q})
    index = {v:i for i,v in enumerate(active)}
    data = {tuple(index[v] for v in q):w for q,w in reduced.items()}
    n = len(active)
    weight = sum(map(sum, data.values()))
    coeff, energy = polynomial(data)
    def rounded(code):
        return lift_coloring([(code >> (2*i)) & 3 for i in range(n)], data)
    if not data:
        return {"yes": k == 0, "score":offset, "method":"constant", "tree":comb(taxa)}
    if not k:
        bits = (1 << j for j in range(2*n))
        tree = rounded(greedy_mean(coeff, bits))
        method = "mean"
    elif n >= 192*k:
        tree = rounded(rank_coloring(coeff))
        method = "rank"
    elif energy >= 8*(82*48*k)**2:
        tree = rounded(energy_coloring(coeff, n, 48*k))
        method = "energy"
    else:
        _, tree = exact_tree(n, data)
        method = "exact"
    value = sum(w[displayed(tree, q)] for q,w in data.items())
    yes = 3*value >= weight+3*k
    if method != "exact" and not yes:
        raise ArithmeticError("constructed tree misses certified threshold")
    # Deep caterpillars can exceed Python's recursion limit.
    stack = [(tree, False)]
    built = []
    while stack:
        node, visited = stack.pop()
        if visited:
            right, left = built.pop(), built.pop()
            built.append((left, right))
        elif isinstance(node, tuple):
            stack.extend(((node, True), (node[1], False), (node[0], False)))
        else:
            built.append(taxa[active[node]])
    witness = comb(built + [v for i,v in enumerate(taxa) if i not in index])
    return {"yes":yes, "score":offset+value, "tree":witness, "method":method}


if __name__ == "__main__":
    result = solve(**json.load(sys.stdin))
    tree = result.pop("tree")
    sys.stdout.write(json.dumps(result)[:-1] + ', "tree": ')
    pending = [tree]
    close, comma = object(), object()
    while pending:
        item = pending.pop()
        if item is close:
            sys.stdout.write("]")
        elif item is comma:
            sys.stdout.write(",")
        elif isinstance(item, tuple):
            sys.stdout.write("[")
            pending.extend((close, item[1], comma, item[0]))
        else:
            sys.stdout.write(json.dumps(item))
    print("}")
