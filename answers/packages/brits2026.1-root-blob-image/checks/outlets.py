"""Independent state sums for the switching path constructions."""
from fractions import Fraction as F
from itertools import product
from verify import kernel, mul, k3_rates, strict


def equivariant():
    # The transposition fixes state 2. The marginals need not be uniform or equal.
    s = range(3)
    cells = ((20, 3, 6), (3, 20, 6), (10, 10, 2))
    total = sum(map(sum, cells))
    j = {(x, y): F(cells[x][y], total) for x, y in product(s, repeat=2)}
    mu = [sum(j[x, y] for y in s) for x in s]
    nu = [sum(j[x, y] for x in s) for y in s]
    m = {(x, y): j[x, y] / mu[x] for x, y in j}
    p = (1, 0, 2)
    for paths in ([(F(1), 1, 0)], [(F(3, 7), 1, 2), (F(4, 7), 2, 0)]):
        bound = max(a+b for w, a, b in paths)
        t = 1 - min(m.values()) / (2*(bound+1))
        c = sum(w*t**(a+b) for w, a, b in paths)
        bmat = {(x, y): (m[x, y]-(1-c)*nu[y])/c for x, y in j}
        reset = {(x, y): t*(x == y)+(1-t)*mu[y] for x, y in j}
        for mat in (bmat, reset):
            assert min(mat.values()) > 0
            assert all(sum(mat[x, y] for y in s) == 1 for x in s)
            assert all(mat[p[x], p[y]] == mat[x, y] for x, y in j)
        joint = dict.fromkeys(j, F(0))
        for w, a, b in paths:
            # Enumerate the ancestral state and both downward branches.
            for states in product(s, repeat=2+a+b):
                z = states[0]
                left = (z,) + states[1:1+a]
                right = (z,) + states[1+a:-1]
                mass = w*mu[z]*bmat[right[-1], states[-1]]
                for branch in (left, right):
                    for x, y in zip(branch, branch[1:]):
                        mass *= reset[x, y]
                joint[left[-1], states[-1]] += mass
        assert joint == j


def passage(path):
    states = range(4)
    row = [F(1), F(0), F(0), F(0)]
    for channel in path:
        p = kernel(channel)
        row = [sum(row[i]*p[i ^ j] for i in states) for j in states]
    return row


def conditional_paths():
    paths = (((F(1, 3), 2), (F(2, 3), 4)), ((F(5, 7), 3), (F(2, 7), 5)))
    for x, y, z in ((F(2, 5), F(2, 5), F(1, 10)), (F(4, 7), F(1, 3), F(1, 6))):
        target = (x, y, z)
        assert strict(target) and not k3_rates(target)
        m = min(1-x, 1-y, 1-z, *[4*v for v in kernel(target)[1:]])
        t = 1 - m/12
        coeff = [sum(w*t**k for w, k in arm) for arm in paths]
        c = (1-m+min(coeff))/2
        u, v = (x+y)/(c+z), z/c
        p = (x/c-u*v)/(u-u*v)
        assert 0 < p < 1
        mean = [F(0)]*4
        for h, cond, d, a in zip((p, 1-p), paths, coeff, ((u, u*v, v), (u*v, u, v))):
            chosen = tuple(c*r/d for r in a)
            assert strict(chosen) and k3_rates(chosen)
            for weight, k in cond:
                out = passage([chosen] + [(t,)*3]*k)
                mean = [q + h*weight*b for q, b in zip(mean, out)]
        assert tuple(mean) == kernel(target)


def k2_face():
    # A shortcut of length two matches two consecutive unit segments.
    face = lambda x: (x, x*x, x)
    edge = lambda n: face(F(3, 4)**n)
    paths = [[edge(1), edge(2), edge(1)], [edge(1)]*4]
    assert all(passage(path) == list(kernel(edge(4))) for path in paths)
    paths[1][2] = edge(2)
    u, v, _ = [sum(vals)/2 for vals in zip(*(mul(*path) for path in paths))]
    assert v-u*u == (edge(4)[0]-edge(5)[0])**2/4 > 0


if __name__ == "__main__":
    equivariant()
    conditional_paths()
    k2_face()
    print("Invariant state sums, unequal branch lengths and the rate boundary passed.")
