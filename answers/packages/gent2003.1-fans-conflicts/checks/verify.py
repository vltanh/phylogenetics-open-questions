"""Cross-check the fixed-point code by independent labelled hierarchies."""
from itertools import combinations, product
from collections import Counter


def valid(matrix):
    n = len(matrix)
    return all(matrix[i][k] >= min(matrix[i][j], matrix[j][k])
               for i, j, k in product(range(n), repeat=3))


def rank(matrix):
    return tuple(tuple(sum(z < v for z in row) for v in row) for row in matrix)


def partitions(labels):
    if not labels:
        yield ()
        return
    i, *rest = labels
    for p in partitions(rest):
        yield ((i,),) + p
        for j, block in enumerate(p):
            yield p[:j] + ((i,) + block,) + p[j+1:]


def hierarchies(labels):
    full = frozenset(labels)
    if len(labels) == 1:
        yield frozenset({full})
        return
    for parts in partitions(labels):
        if len(parts) > 1:
            for children in product(*(hierarchies(p) for p in parts)):
                yield frozenset({full}).union(*children)


def encode(hierarchy, n):
    return tuple(tuple(n - min(len(c) for c in hierarchy if i in c and j in c)
                       for j in range(n)) for i in range(n))


def decode(matrix):
    return frozenset(frozenset(k for k, w in enumerate(row) if w >= v)
                     for row in matrix for v in row)


def signature(m):
    def local(i,j,k):
        p = [m[i][j],m[i][k],m[j][k]]
        return 3 if len(set(p)) == 1 else p.index(max(p))
    return tuple(local(*q) for q in combinations(range(len(m)), 3))


def main():
    for n in range(2, 7):
        h = set(hierarchies(tuple(range(n))))
        fixed = {encode(t,n) for t in h}
        assert {decode(m) for m in fixed} == h
        assert len(fixed) == len(h)
        assert all(valid(m) and rank(m) == m for m in fixed)
        if n <= 4:
            attained = set()
            for values in product(range(n-1), repeat=n*(n-1)//2):
                m = [[n-1]*n for _ in range(n)]
                for (i,j),v in zip(combinations(range(n),2),values):
                    m[i][j] = m[j][i] = v
                if valid(m):
                    z = rank(m)
                    assert z in fixed and signature(z) == signature(m)
                    attained.add(z)
            assert attained == fixed
        if n == 3:
            values = Counter(sum(s[0] == x for x in (0,3)) for s in map(signature,fixed))
            assert values == {1:2, 0:2}
        print(f"{n} taxa: {len(h)} distinct rooted topologies")


if __name__ == "__main__":
    main()
