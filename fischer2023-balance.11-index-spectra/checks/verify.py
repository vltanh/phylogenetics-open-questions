#!/usr/bin/env python3
"""Independent shape enumeration and constructive witnesses; standard library only."""
from functools import cache

LEAF = ()

def admissible(n, k):
    return (n == 1 and k == 0) or (
        n >= 2 and n.bit_count() <= k + 1 and k + 2 <= n
        and (k != 1 or n.bit_count() != 1))

@cache
def shapes(n):
    if n == 1:
        return (LEAF,)
    return tuple((a, b) for i in range(1, n // 2 + 1)
                 for a in shapes(i) for b in shapes(n - i)
                 if i < n - i or a <= b)

@cache
def statistics(t):
    if t == LEAF:
        return 1, 0, 0, LEAF
    a, b = t
    na, ja, sa, ca = statistics(a)
    nb, jb, sb, cb = statistics(b)
    return (na + nb, ja + jb + (na != nb), sa + sb + (ca != cb),
            tuple(sorted((ca, cb))))

def inflate(t):
    return (LEAF, LEAF) if t == LEAF else (inflate(t[0]), inflate(t[1]))

def witness(n, k):
    """Build the simultaneous witness in the proof, without recursive control flow."""
    if not admissible(n, k):
        raise ValueError("This leaf count and index value are infeasible")
    steps = []
    while n > 4:
        m = n // 2
        if n % 2 == 0 and k + 2 <= m:
            steps.append("double")
            n = m
        elif n % 2 == 1 and k == 2 and (n - 1).bit_count() == 1:
            steps.append("gap")
            n, k = m, 0
        else:
            steps.append("extend")
            n, k = n - 1, k - 1
    cherry = (LEAF, LEAF)
    t = {(1, 0): LEAF, (2, 0): cherry,
         (3, 1): (LEAF, cherry), (4, 0): (cherry, cherry),
         (4, 2): (LEAF, (LEAF, cherry))}[n, k]
    for step in reversed(steps):
        if step == "double":
            t = inflate(t)
        elif step == "gap":
            t = (t, (LEAF, t))
        else:
            t = (LEAF, t)
    return t

def main():
    total = 0
    for n in range(1, 17):
        ts = shapes(n)
        total += len(ts)
        js = {statistics(t)[1] for t in ts}
        ss = {statistics(t)[2] for t in ts}
        expected = {k for k in range(n) if admissible(n, k)}
        assert js == ss == expected, (n, js, ss, expected)
        assert all(statistics(t)[1] <= statistics(t)[2] for t in ts)
    witnesses = 0
    for n in range(1, 129):
        for k in range(n):
            if admissible(n, k):
                t = witness(n, k)
                assert statistics(t)[:3] == (n, k, k)
                witnesses += 1
    for n in (255, 256, 257, 511, 512, 513, 1023, 1024, 1025):
        for k in (0, 1, 2, 3, 4, 10):
            if admissible(n, k):
                assert statistics(witness(n, k))[:3] == (n, k, k)
    try:
        witness(8, 1)
    except ValueError:
        pass
    else:
        raise AssertionError("Forbidden value accepted")
    print(f"All {total:,} unordered binary shapes through 16 leaves: spectra agree exactly.")
    print(f"All {witnesses:,} admissible pairs through 128 leaves: simultaneous witnesses checked.")
    print("Additional dyadic-boundary witnesses through 1025 leaves and forbidden-value control passed.")

if __name__ == "__main__":
    main()
