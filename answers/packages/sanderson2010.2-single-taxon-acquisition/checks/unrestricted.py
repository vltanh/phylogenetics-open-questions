"""Check arbitrary missing-cell edits via the residual two-block connectivity test."""
from itertools import combinations
from random import Random


def data(u, sets, m):
    n = 3 + u * m
    fixed = [set(q) for q in combinations(range(n), 4) if 0 not in q or 1 not in q]
    rows = fixed + [{0, 1, 2}] + [{1, 2} | {3 + x*m + j for x in s for j in range(m)}
                                  for s in sets]
    return n, rows, len(fixed) + 1


def connected(n, rows, edit):
    changed = {}
    for i, t in edit:
        assert t not in rows[i]
        changed.setdefault(i, set()).add(t)
    components = [{t} for t in range(2, n)]
    for i, original in enumerate(rows):
        row = original | changed.get(i, set())
        if not {0, 1} <= row:
            continue
        meet = [s for s in components if row & s]
        if meet:
            components = [s for s in components if not row & s] + [set.union(*meet)]
    return len(components) == 1


def verify():
    rng = Random(443)
    tests = 0
    for u, sets in [(1, [set(), {0}]), (2, [{0}, {1}, {0, 1}, set()])]:
        m = 5*u+1
        n, rows, first = data(u, sets, m)
        # Check every canonical plan, and every one-cell edit for the one-element universe.
        cases = [set((first+i, 0) for i in c)
                 for k in range(len(sets)+1) for c in combinations(range(len(sets)), k)]
        if u == 1:
            cases += [{(i,t)} for i, row in enumerate(rows) for t in set(range(n))-row]
        # Include noncanonical edits in both candidate and background loci.
        for _ in range(50):
            edits = set()
            for _ in range(rng.randint(0, u)):
                i = rng.randrange(len(rows))
                edits.add((i, rng.choice(sorted(set(range(n)) - rows[i]))))
            cases.append(edits)
        for edits in cases:
            decisive = connected(n, rows, edits)
            active = {i for i in range(len(sets)) if (first+i, 0) in edits}
            covered = set().union(*(sets[i] for i in active)) == set(range(u))
            if len(edits) <= u:
                assert decisive == covered
            if all(i >= first and t == 0 for i, t in edits):
                assert decisive == covered
            tests += 1
    print(f"{tests:,} cloned-matrix completion checks passed.")


if __name__ == "__main__":
    verify()
