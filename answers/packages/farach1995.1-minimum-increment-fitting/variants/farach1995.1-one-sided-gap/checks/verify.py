"""Check all pair bounds for small ray-placement instances (standard library only)."""
from itertools import product, combinations

n = 3
clauses = list(product(*[[(i, False), (i, True)] for i in range(n)]))
V = ([('v',)] + [('h', i) for i in range(n)] +
     [('l', (i, b)) for i in range(n) for b in (False, True)] +
     [('c', j, k) for j in range(len(clauses)) for k in range(3)])

def base(x, y):
    if x == y:
        return 0
    if x[0] > y[0]:
        return base(y, x)
    a, b = x[0], y[0]
    if (a, b) in [('c', 'v'), ('h', 'v')]:
        return 0
    if (a, b) == ('l', 'v'):
        return 700
    if (a, b) == ('h', 'h'):
        return 200
    if (a, b) == ('h', 'l'):
        return 600 if x[1] == y[1][0] else 1000
    if (a, b) == ('l', 'l'):
        return 2000 if x[1][0] == y[1][0] else 1800
    if (a, b) == ('c', 'l'):
        return 700 if any(clauses[x[1]][k] == y[1]
                          for k in range(3) if k != x[2]) else 900
    if (a, b) == ('c', 'c'):
        return 200 if x[1] == y[1] else 0
    if (a, b) == ('c', 'h'):
        return 0
    raise ValueError(x, y)

count = 0
for ass in product((False, True), repeat=n):
    choices = {j: [k for k, l in enumerate(cl) if l[1] == ass[l[0]]]
               for j, cl in enumerate(clauses)}
    active = [x for x in V if x[0] != 'c' or choices[x[1]]]
    for selected in product(*(choices[j] for j in range(len(clauses)) if choices[j])):
        S = dict(zip([j for j in range(len(clauses)) if choices[j]], selected))
        def pos(x):
            if x[0] == 'v':
                return (0, False), 0
            if x[0] == 'h':
                return (x[1], not ass[x[1]]), 100
            if x[0] == 'l':
                return x[1], 900 if x[1][1] == ass[x[1][0]] else 1100
            j, k = x[1:]
            return ((0, False), 0) if k == S[j] else (clauses[j][3-k-S[j]], 200)
        for x, y in combinations(active, 2):
            p, h = pos(x)
            q, g = pos(y)
            d = abs(h-g) if p == q else h+g
            B = base(x, y)
            assert B <= d <= B+400, (x, y, B, d, ass, S)
            count += 1
assert count == 89280
assert 2*1151 - 2158 == 144 < 200
print(f"checked {count} pair bounds and the final contradiction constant")
