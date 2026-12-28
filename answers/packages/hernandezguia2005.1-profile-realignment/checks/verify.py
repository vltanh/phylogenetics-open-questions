"""Verify exact merge recursions, proposal balance and duplicate barriers."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from random import Random

from realign import (GAP, MOVES, MergeTable, accept_ratio, energy, hybrid_step,
                     local_neighbors, merge, project)


def substitution(a, b):
    if a != b:
        return 6
    return -17 if a == "W" else -2


@cache
def paths(a, b):
    if a == b == 0:
        return ((),)
    return tuple(((x, y),) + rest for x, y in MOVES if x <= a and y <= b
                 for rest in paths(a - x, b - y))


def random_profile(rng, rows, width):
    profile = tuple("".join(rng.choice("AW--") for _ in range(width)) for _ in range(rows))
    return project(profile, range(rows))


def check_tables(rng):
    instances = [
        (("A-W", "AW-", "A-W"), ("-WA", "WA-")),
        (("AAAA",), ("--A-W", "W-WAW", "WA-A-", "--WW-")),
        (("",), ("-WAAA", "W-W--")),
        (("AAWAW",), ("AAA--", "W--W-", "-A-AA")),
    ]
    instances.extend(
        (random_profile(rng, rng.choice((1, 1, 2, 3)), rng.randrange(6)),
         random_profile(rng, rng.choice((1, 2, 3, 4)), rng.randrange(6)))
        for _ in range(100)
    )
    count = 0
    for first, second in instances:
        for surcharge in (0, 1, 4):
            base = rng.choice((Q(1), Q(2, 3), Q(1, 2)))
            within = energy(first, substitution, 3, surcharge) + energy(second, substitution, 3, surcharge)
            path_energies = {
                path: energy(merge(first, second, path), substitution, 3, surcharge) - within
                for path in paths(len(first[0]), len(second[0]))
            }
            methods = ("patterns", "history") if len(first) == 1 else ("patterns",)
            for method in methods:
                table = MergeTable(first, second, substitution, 3, surcharge, base, method)
                assert table.mass == sum(base**v for v in path_energies.values())
                assert table.minimum == min(path_energies.values()) == path_energies[table.traceback()]
                assert table.path_cost(table.traceback(rng)) in path_energies.values()
                for path, optimum in path_energies.items():
                    assert table.path_cost(path) == optimum
                    count += 1
    return count


def check_balance():
    count = 0
    for beta, eta, e1, e2, p1, p2 in product(
            (Q(1), Q(2, 3), Q(1, 3)), (Q(1), Q(1, 2), Q(1, 4)),
            range(-3, 5), range(-3, 5), (Q(1, 3), Q(1)), (Q(1, 4), Q(1))):
        one = accept_ratio(beta, eta, e1, e2, p1, p2)
        two = accept_ratio(beta, eta, e2, e1, p2, p1)
        assert beta**e1 * p1 * eta**e2 * one == beta**e2 * p2 * eta**e1 * two
        count += 1
    return count


def canonical(rows):
    return project(rows, range(len(rows)))


def coalesce(rows, types, surcharge):
    old = tuple(rows)
    for kind in types:
        indexes = types[kind]
        while True:
            distinct = tuple(dict.fromkeys(rows[i] for i in indexes))
            if len(distinct) < 2:
                break
            x, y = distinct[:2]
            before = energy(rows, substitution, 3, surcharge)
            for a, b in ((x, y), (y, x)):
                attempt = list(rows)
                candidate = next(i for i in indexes if attempt[i] == a)
                attempt[candidate] = b
                if energy(attempt, substitution, 3, surcharge) <= before:
                    break
            else:
                raise AssertionError("No non-increasing direction in the transfer")
            base = before
            for i in indexes:
                if rows[i] != a:
                    continue
                proposed = list(rows)
                proposed[i] = b
                other = tuple(j for j in range(len(rows)) if j != i)
                assert project(proposed, other) == project(rows, other)
                new = energy(proposed, substitution, 3, surcharge)
                assert new <= base
                rows, base = proposed, new
    actual_types = tuple(types.values())
    if len(actual_types) == 1:
        result = canonical(rows)
    else:
        left, right = actual_types
        first, second = project(rows, left), project(rows, right)
        path = MergeTable(first, second, substitution, 3, surcharge).traceback()
        combined = merge(first, second, path)
        result = tuple(combined[(left + right).index(i)] for i in range(len(rows)))
    assert energy(result, substitution, 3, surcharge) <= energy(old, substitution, 3, surcharge)
    return result


@cache
def group_paths(remaining):
    if not any(remaining):
        return ((),)
    result = []
    for step in product((0, 1), repeat=len(remaining)):
        if any(step) and all(k >= x for k, x in zip(remaining, step)):
            result.extend((step,) + sub for sub in group_paths(tuple(k-x for k, x in zip(remaining, step))))
    return tuple(result)


def group_merge(words, path):
    used = [0] * len(words)
    rows = [[] for w in words]
    for step in path:
        for i, advance in enumerate(step):
            rows[i].append(words[i][used[i]] if advance else GAP)
            used[i] += advance
    return tuple("".join(row) for row in rows)


def check_duplicates(rng):
    checked = 0
    for words in (("AW", "AW", "WA"), ("AW", "AW", "AW"), ("WA", "AW", "WA", "AW")):
        groupings = {w: tuple(i for i, x in enumerate(words) if x == w) for w in words}
        candidates = group_paths(tuple(map(len, words)))
        if len(words) > 3:
            tested_paths = rng.sample(candidates, 100)
        else:
            tested_paths = candidates
        for surcharge in (0, 1, 5):
            optimum = min(energy(group_merge(words, p), substitution, 3, surcharge)
                          for p in candidates)
            for encoded in tested_paths:
                result = coalesce(list(group_merge(words, encoded)), groupings, surcharge)
                assert energy(result, substitution, 3, surcharge) == optimum
                checked += 1
    return checked


def check_cold():
    checked = 0
    for n in (1, 2):
        a, b = "W" * n + "A" * (2 * n), "A" * (2 * n) + "W" * n
        paths_here = paths(3*n, 3*n)
        counts = Counter()
        for path in paths_here:
            rows = merge((a,), (b,), path)
            counts[sum(x == y == "W" for x, y in zip(*rows))] += 1
        B = 2 * n * (6 * n + 1)
        assert counts[n] == 1
        for r in range(1, n):
            assert counts[n-r] <= B**(2*r)
        for surcharge in (0, 5):
            for base in (Q(1, 2), Q(1, 3)):
                partition = MergeTable((a,), (b,), substitution, 3, surcharge, base).mass
                no_cross = sum(
                    base**energy(rows, substitution, 3, surcharge)
                    for path in paths_here
                    for rows in (merge((a,), (b,), path),)
                    if not any(x == y == "W" for x, y in zip(*rows))
                )
                q = len(paths_here) * base**(7*n)
                t = B**2 * base**23
                assert no_cross / partition <= q and t < 1
                assert base**(-5*n) / partition >= 1 / (1 + t/(1-t) + q)
                checked += 1
    return checked


def check_hybrid(rng):
    words = ("AW", "AW", "WA")
    previous = words
    calls = 0
    for proposal in (None, Q(1)):
        for _ in range(200):
            updated = hybrid_step(previous, ((0,), (1,), (2,), (0, 1)), substitution, 3, 1,
                                  Q(1, 2), rng, proposal_base=proposal)
            assert tuple(row.replace(GAP, "") for row in updated) == words
            assert canonical(updated) == updated
            for candidate in local_neighbors(updated):
                assert updated in local_neighbors(candidate)
            previous = updated
            calls += 1
    return calls


if __name__ == "__main__":
    rng = Random(200501)
    print(f"Checked {check_tables(rng)} merge paths, {check_balance()} marked balance identities, "
          f"{check_duplicates(rng)} duplicate starts, {check_cold()} cold-jump examples, "
          f"and {check_hybrid(rng)} mixed steps.")
