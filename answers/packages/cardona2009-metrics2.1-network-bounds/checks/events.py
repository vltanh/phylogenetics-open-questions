"""Validate the event formula and compute diameters up to eight leaves."""

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from itertools import combinations_with_replacement, permutations, product
import json
from math import comb, factorial
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from verify import (
    add_arc, capacity, expansions, family_bound, network_data, parents_of, refined_bound,
    universal_bound,
)


def schedules(n, partial=((0, 0),)):
    """Order lines by birth, breaking ties by increasing masks on earlier lines."""
    width = len(partial)
    if width == n:
        yield partial
        return
    for size in range(1, n - width + 1):
        for masks in combinations_with_replacement(range(1, 1 << width), size):
            yield from schedules(n, partial + tuple((width, mask) for mask in masks))


def graph(code):
    n = len(code)
    assert tuple(code[0]) == (0, 0)
    stages = [{n} for _ in code]
    for j, (t, mask) in enumerate(code):
        if j:
            assert 0 < t < n and 0 < mask < (1 << n)
        if mask.bit_count() > 1:
            stages[j].add(t)
        for i in range(n):
            if mask >> i & 1:
                assert code[i][0] < t
                stages[i].add(t)
    heads = [min(times) for times in stages]

    def slot(i, t):
        if i == 0 and t == heads[0]:
            return "root"
        return i + 1 if t == n else (i, t)

    arcs = {"root": set()}
    for i, times in enumerate(stages):
        times = sorted(times)
        for s, t in zip(times, times[1:]):
            add_arc(arcs, slot(i, s), slot(i, t))
        for j, (t, mask) in enumerate(code):
            if mask >> i & 1:
                add_arc(arcs, slot(i, t), slot(j, heads[j]))
    return arcs


def travel_profile(arcs, n):
    """Boolean path budgets and vertex deletions with bit sets of destinations."""
    vertices = list(arcs)
    index = {v: i for i, v in enumerate(vertices)}
    links = [(index[v], index[w]) for v, children in arcs.items() for w in children]
    count = len(vertices)
    start = index["root"]
    tips = [index[i] for i in range(1, n + 1)]

    def budgets(excluded):
        row = [0 if x == excluded else 1 << x for x in range(count)]
        yield row
        for _ in range(2 * n):
            new = row.copy()
            for x, y in links:
                if x != excluded:
                    new[x] |= row[y]
            yield new
            row = new

    layers = list(budgets(None))
    reach = layers[-1]
    required = [0] * count
    for x in range(count):
        active = 1 << start if x != start else 0
        for _ in range(2 * n):
            new = active
            for a, b in links:
                if active >> a & 1 and b != x:
                    new |= 1 << b
            if new == active:
                break
            active = new
        if n <= 4:
            assert active == list(budgets(x))[-1][start]
        required[x] = reach[start] & ~active

    result = {}
    for i, a in enumerate(tips, 1):
        for j, b in enumerate(tips, 1):
            if i == j:
                continue
            both = (1 << a) | (1 << b)
            possible = [x for x in range(count) if reach[x] & both == both and required[x] & both]
            common = reach[start]
            for x in possible:
                common &= reach[x]
            (last,) = [x for x in possible if common >> x & 1]
            result[i, j] = sum(not (row[last] >> a & 1) for row in layers[:-1])
    return result


def flat(profile, order):
    return bytes(profile[i, j] for i in order for j in order if i != j)


def canonical(profile, n):
    # Sorting signatures leaves only permutations inside equal classes.
    groups = {}
    for i in range(1, n + 1):
        key = tuple(sorted((profile[i, j], profile[j, i]) for j in range(1, n + 1) if i != j))
        groups.setdefault(key, []).append(i)
    variants = Counter()
    first = {}
    for parts in product(*(permutations(groups[k]) for k in sorted(groups))):
        order = sum(parts, ())
        entry = flat(profile, order)
        variants[entry] += 1
        first.setdefault(entry, order)
    key = min(variants)
    assert factorial(n) % variants[key] == 0
    return key, factorial(n) // variants[key], first[key]


def event_inventory(n):
    table = {}
    total = 0
    for code in schedules(n):
        total += 1
        arcs = graph(code)
        profile, depths = network_data(arcs, n)
        assert all(x <= c for x, c in zip(depths, capacity(n)))
        assert travel_profile(arcs, n) == profile
        key, size, order = canonical(profile, n)
        table.setdefault(key, (size, code, order))
        assert size == table[key][0]
    assert total == schedule_count(n)
    return table, total


def schedule_count(n):
    counts = [0, 1]
    for b in range(2, n + 1):
        counts.append(sum(counts[a] * comb((1 << a) - 2 + b - a, b - a) for a in range(1, b)))
    return counts[n]


def expanded_inventory(previous, n):
    result = {}
    for network in previous.values():
        for arcs in expansions(network, n):
            profile, depths = network_data(arcs, n)
            assert all(x <= c for x, c in zip(depths, capacity(n)))
            key = canonical(profile, n)[0]
            result.setdefault(key, arcs)
    return result


def labelled_arrays(n):
    """Enumerate all raw times with line zero initial, then all choices of root."""
    weights = Counter()
    for times in product(range(1, n), repeat=n-1):
        times = (0, *times)
        allowed = [sum(1 << i for i in range(n) if times[i] < t) for t in times]
        options = [[m for m in range(1, 1 << n) if m & a == m] for a in allowed[1:]]
        for feeds in product(*options):
            arcs = graph(tuple(zip(times, (0, *feeds))))
            profile = travel_profile(arcs, n)
            for root in range(n):
                order = list(range(1, n + 1))
                order[0], order[root] = order[root], order[0]
                weights[flat(profile, order)] += 1
    return weights


def arithmetic(n, expected):
    pairs = n*(n-1)
    weights = labelled_arrays(n)
    assert len(weights) == expected
    base = 2**(n*n) * (n * n**n * 2**(n*n))**2 + 2
    powers = [base**i for i in range(2*n*pairs + 1)]
    values = []
    maxima = []
    for mask in range(1 << pairs):
        scores = Counter()
        for x, weight in weights.items():
            scores[sum(v if mask >> i & 1 else 2*n-v for i, v in enumerate(x))] += weight
        values.append(sum(powers[side] * count for side, count in scores.items()))
        maxima.append(max(scores))
    offset = pairs * 2*n
    # Diagonal signs have no effect on scores. Each choice has 2**n extensions.
    moment = (1 << n) * sum(a*b for a, b in zip(values, reversed(values)))
    diameter = max(a + b for a, b in zip(maxima, reversed(maxima))) - offset
    assert base**(diameter + offset) <= moment < base**(diameter + offset + 1)
    return {"legal_arrays": sum(weights.values()), "diameter": diameter,
            "moment_hex_sha256": sha256(format(moment, "x").encode()).hexdigest()}


def unpruned(n, matrices):
    indices = [(x, y) for x in range(n) for y in range(n) if x != y]
    shifts = [[indices.index((perm[x], perm[y])) for x, y in indices]
              for perm in permutations(range(n))]
    return max(sum(abs(a[k] - b[j]) for j, k in enumerate(shift))
               for i, a in enumerate(matrices) for b in matrices[i:] for shift in shifts)


def solution(binary, n, table):
    matrices = sorted(table, key=lambda key: (-sum(abs(v-2) for v in key), key))
    stream = b"".join(matrices)
    output = subprocess.check_output([binary, str(n)], input=stream)
    diameter, _, i, j, *perm = map(int, output.split())
    assert sorted(perm) == list(range(n))
    left = table[matrices[i]]
    right = table[matrices[j]]
    order = tuple(left[2][x] for x in perm)
    a = flat(network_data(graph(left[1]), n)[0], order)
    b = flat(network_data(graph(right[1]), n)[0], right[2])
    assert b == matrices[j]
    assert diameter == sum(abs(x-y) for x, y in zip(a, b))
    if n <= 4:
        assert unpruned(n, matrices) == diameter
    if n >= 3:
        assert family_bound(n) <= diameter <= min(universal_bound(n), refined_bound(n))
    for code in (left[1], right[1]):
        arcs = graph(code)
        assert network_data(arcs, n)[0] == travel_profile(arcs, n)
        assert all(len(r) <= 2 for r in arcs.values())
        assert all(len(r) <= 2 for r in parents_of(arcs).values())
    return {"diameter": diameter, "sorted_profiles_sha256": sha256(stream).hexdigest(),
            "witness": [{"events": row[1], "label_to_line": [k-1 for k in relabelling]}
                        for row, relabelling in ((left, order), (right, right[2]))]}


def packed_inventory(stream, n):
    # The thresholds are checked against the achieved distance and measured maxima.
    u, v = {6: (0, 0), 7: (67, 67), 8: (98, 104)}[n]
    run = subprocess.run([stream, str(n), str(u), str(v)], check=True, capture_output=True)
    count, kept, max2, max3 = map(int, run.stderr.split())
    block = 2*n + n*(n-1)
    assert kept*block == len(run.stdout)
    assert count == schedule_count(n)
    omitted_bound = max([0] + [a+b-1 for a, b in ((u, max2), (v, max3)) if a > 0])
    table = {}
    codes = set()
    for offset in range(0, len(run.stdout), block):
        event = run.stdout[offset:offset+2*n]
        assert event not in codes
        codes.add(event)
        code = tuple(zip(event[::2], event[1::2]))
        entry = run.stdout[offset+2*n:offset+block]
        assert u <= sum(abs(x-2) for x in entry) <= max2
        assert v <= sum(abs(x-3) for x in entry) <= max3
        profile, depths = network_data(graph(code), n)
        assert all(x <= c for x, c in zip(depths, capacity(n)))
        assert entry == flat(profile, range(1, n+1))
        key, size, order = canonical(profile, n)
        table.setdefault(key, (size, code, order))
    if n == 6:
        assert count == kept
    return table, {"ordered_schedules": count, "retained_schedules": kept,
                   "retained_unlabelled_profiles": len(table), "radius_maxima": [max2, max3],
                   "radius_cutoffs": [u, v], "omitted_upper_bound": omitted_bound}


def run(binary, stream, largest):
    result = []
    expanded = {None: {"root": {1, 2}, 1: set(), 2: set()}}
    for n in range(2, largest+1):
        if n <= 6:
            table, total = event_inventory(n)
            if n > 2:
                expanded = expanded_inventory(expanded, n)
                assert expanded.keys() == table.keys()
            profiles = sum(item[0] for item in table.values())
            entry = {"leaves": n, "ordered_schedules": total, "unlabelled_profiles": len(table),
                     "labelled_profiles": profiles, **solution(binary, n, table)}
            if n <= 4:
                entry["arithmetic"] = arithmetic(n, profiles)
                assert entry["arithmetic"]["diameter"] == entry["diameter"]
            if n <= 5:
                assert entry["diameter"] == {2: 0, 3: 6, 4: 20, 5: 45}[n]
            if n == 6:
                assert profiles == 2533628
                check, stats = packed_inventory(stream, n)
                assert table.keys() == check.keys()
                entry["radius_maxima"] = stats["radius_maxima"]
        else:
            table, stats = packed_inventory(stream, n)
            entry = {"leaves": n, **stats, **solution(binary, n, table)}
            assert entry["omitted_upper_bound"] <= entry["diameter"]
        result.append(entry)
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--largest", type=int, choices=range(2, 9), default=8)
    parser.add_argument("--check", action="store_true", help="check the stored results")
    args = parser.parse_args()
    scratch = Path(os.environ.get("NODAL_SCRATCH", Path.home() / ".local/state/agent-scratch/nodal-computation"))
    scratch.mkdir(exist_ok=True, parents=True)
    root = Path(__file__).resolve().parent
    with TemporaryDirectory(dir=scratch) as working:
        for name in ("relative", "stream"):
            subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3", "-Wall",
                            "-Wextra", "-Werror", "-pedantic", str(root / (name + ".cpp")),
                            "-o", Path(working) / name], env={**os.environ, "TMPDIR": working},
                           check=True)
        results = run(Path(working) / "relative", Path(working) / "stream", args.largest)
    if args.check:
        expected = json.loads((root / "diameters.json").read_text())
        assert json.loads(json.dumps(results)) == expected[:args.largest-1]
        print("Event inventories, relative permutations and witness distances agree.")
    else:
        print(json.dumps(results, indent=2))
