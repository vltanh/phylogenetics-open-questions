"""Independent forest products and radial normalization checks."""
import itertools
import math
import random


def graph_paths(n, rng):
    adj = {i: [] for i in range(2 * n)}
    for i in range(1, 2 * n):
        if i > 2 and rng.random() < 0.10:
            continue
        j = rng.randrange(i)
        q = rng.uniform(0.19, 0.88)
        adj[i].append((j, q))
        adj[j].append((i, q))
    pairs = {}
    leaves = rng.sample(range(2 * n), n)
    for a, u in enumerate(leaves):
        frontier = [(u, None, [])]
        found = {}
        while frontier:
            v, parent, path = frontier.pop()
            found[v] = path
            frontier.extend((w, v, path+[q]) for w, q in adj[v] if w != parent)
        for b in range(a+1, n):
            pairs[a,b] = found.get(leaves[b])
    return pairs


def corr(paths, exponent):
    return {key: (0.0 if p is None else math.prod(q**exponent for q in p))
            for key, p in paths.items()}


def four_point(x, n):
    def entry(i, j):
        return 1.0 if i == j else x[min(i, j), max(i, j)]
    for i, j, k, l in itertools.combinations_with_replacement(range(n), 4):
        values = sorted((entry(i,j)*entry(k,l), entry(i,k)*entry(j,l), entry(i,l)*entry(j,k)))
        if abs(values[0]-values[1]) > 1e-11:
            return False
    return True


def main():
    rng = random.Random(280)
    tested = 0
    for n in range(2, 10):
        for _ in range(25):
            paths = graph_paths(n, rng)
            x = corr(paths, 1)
            assert four_point(x, n)
            m = max(x.values())
            if not m:
                continue
            for a in [.12, .5, .91]:
                exponent = math.log(a) / math.log(m)
                y = corr(paths, exponent)
                assert abs(max(y.values())-a) < 1e-13 and four_point(y,n)
                for k in x:
                    assert abs(y[k]-x[k]**exponent) < 1e-13
                    assert abs(y[k]**(1/exponent)-x[k]) < 1e-13
                lo, hi = 0.0, 1.0
                for _ in range(65):
                    r = (lo+hi)/2
                    score = 1-math.prod(1-z**(-math.log(r)) for z in x.values())
                    if score < a:
                        lo = r
                    else:
                        hi = r
                assert abs(score-a) < 1e-12
            tested += 1
    chain = {(0,1): .5, (1,2): .5, (0,2): .25}
    assert four_point(chain, 3)
    for t in [1.001,1.1,1.8]:
        assert not four_point({k:t*y for k,y in chain.items()},3)
    print(f"Checked direct edge scaling, three maximum and product sections, and inverse normalization on {tested} non-apex forests on 2–9 taxa.")
    print("The three-taxon path fails the four-point test at every tested outward affine scale.")


if __name__ == '__main__':
    main()
