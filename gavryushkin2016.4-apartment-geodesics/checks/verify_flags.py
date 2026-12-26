"""Independent exact checks of the generalized flag-chord implementation.

Projectors are computed from the original tree's threshold partitions, not
from endpoint flag ranks.  Small partition-flat tests are checked against an
independently enumerated catalogue of all partitions.  No Lean compilation.
"""
from fractions import Fraction as Q
from itertools import combinations
from random import Random
import json

from apartment import (Node, leaves, normalize, pair_tables, recognize,
                       squared_distance)
from flag_chord import (flag_certificate, chord_at, partition_prefixes,
                        common_flag_basis)
from verify import inverse, matmul, transpose


def histories(n, times=None):
    times = list(map(Q, times or range(1, n)))
    out = []

    def rec(active, step):
        if len(active) == 1:
            out.append(normalize(active[0]))
            return
        for i, j in combinations(range(len(active)), 2):
            rest = [x for k, x in enumerate(active) if k not in (i, j)]
            rec(rest + [Node(times[step], (active[i], active[j]))], step + 1)

    rec(list(range(n)), 0)
    return out


def random_history(n, rng, tied=False):
    active = list(range(n))
    times = sorted(Q(rng.randrange(7), rng.randrange(1, 4))
                   for _ in range(n-1)) if tied else list(map(Q, range(1, n)))
    for time in times:
        i, j = sorted(rng.sample(range(len(active)), 2))
        active = [x for k, x in enumerate(active) if k not in (i, j)] + [
            Node(time, (active[i], active[j]))]
    return normalize(active[0])


def projector(columns, d):
    if not columns:
        return [[Q(0)] * d for _ in range(d)]
    matrix = transpose(columns)
    return matmul(matmul(matrix, inverse(matmul(transpose(matrix), matrix))),
                  transpose(matrix))


def flat_projectors(n):
    """All set partitions, independent of the chord recognition code."""
    out = set()

    def visit(blocks, k):
        if k == n:
            columns = []
            for block in blocks:
                for u in block[1:]:
                    columns.append([Q(int(u == z) - int(block[0] == z))
                                    for z in range(n-1)])
            out.add(tuple(map(tuple, projector(columns, n-1))))
            return
        for j in range(len(blocks)):
            visit([b + [k] if i == j else b for i, b in enumerate(blocks)], k+1)
        visit(blocks + [[k]], k+1)

    visit([], 0)
    return out


def independent_feature(t, basis):
    """Construct the spectral map directly from canonical tree partitions."""
    vertices = sorted(leaves(t))
    index = {v: i for i, v in enumerate(vertices)}
    d = len(vertices) - 1
    binv = inverse(basis)
    events = {}

    def visit(x):
        if isinstance(x, int):
            return
        events.setdefault(x.time, []).append(leaves(x))
        for child in x.children:
            visit(child)

    visit(normalize(t))
    parts = [{v} for v in vertices]
    previous = [[Q(0)] * d for _ in range(d)]
    feature = [[Q(0)] * d for _ in range(d)]
    for time, clades in sorted(events.items()):
        for clade in clades:
            touched = [c for c in parts if c & clade]
            parts = [c for c in parts if not c & clade] + [set().union(*touched)]
        columns = []
        for block in parts:
            root = min(block)
            for u in sorted(block):
                if u == root:
                    continue
                diff = [[Q(int(index[u] == z) - int(index[root] == z))]
                        for z in range(d)]
                columns.append([row[0] for row in matmul(binv, diff)])
        current = projector(columns, d)
        feature = [[feature[i][j] + time * (current[i][j] - previous[i][j])
                    for j in range(d)] for i in range(d)]
        previous = current
    return feature


def diagonal(v):
    return [[x if i == j else Q(0) for j in range(len(v))]
            for i, x in enumerate(v)]


def relabel(t, mapping):
    if isinstance(t, int):
        return mapping[t]
    return Node(t.time, tuple(relabel(c, mapping) for c in reversed(t.children)))


def main():
    rng = Random(6180339)
    counts = {"ranked_pairs": 0, "independent_partition_tests": 0,
              "accepted_spectral_path_points": 0, "changed_basis_checks": 0,
              "tied_refinement_checks": 0, "quartet_inequality_checks": 0,
              "random_larger_pairs": 0, "failed_retraction_counterexamples": 0}
    catalogs = {n: flat_projectors(n) for n in range(2, 6)}
    for n in range(2, 5):
        ts = histories(n)
        for t in ts:
            for r in ts:
                cert = flag_certificate(t, r)
                assert independent_feature(t, cert["basis"]) == diagonal(cert["start_times"])
                assert independent_feature(r, cert["basis"]) == diagonal(cert["end_times"])
                old = recognize([t, r])
                if old["success"]:
                    assert cert["attained"]
                    assert cert["squared_lower_bound"] == squared_distance(*old["times"])
                # Independently test every coordinate subset as a partition flat.
                d = n - 1
                for mask in range(1 << d):
                    subset = [i for i in range(d) if mask & (1 << i)]
                    p = projector([[row[i] for row in cert["basis"]] for i in subset], d)
                    expected = tuple(map(tuple, p)) in catalogs[n]
                    # Two whole-eigenvalue groups isolate exactly this subset.
                    got = partition_prefixes(cert, [Q(0) if i in subset else Q(1)
                                                   for i in range(d)])["valid"]
                    assert got == expected
                    counts["independent_partition_tests"] += 1
                counts["ranked_pairs"] += 1
    for n in range(4, 9):
        for _ in range(14):
            t, r = random_history(n, rng, True), random_history(n, rng, True)
            cert = flag_certificate(t, r)
            assert independent_feature(t, cert["basis"]) == diagonal(cert["start_times"])
            assert independent_feature(r, cert["basis"]) == diagonal(cert["end_times"])
            assert pair_tables(chord_at(cert, 0))[0] == pair_tables(t)[0]
            assert pair_tables(chord_at(cert, 1))[0] == pair_tables(r)[0]
            points = cert["breakpoints"]
            probes = points + [(a+b)/2 for a, b in zip(points, points[1:])]
            if cert["attained"]:
                for s in probes:
                    h = [(1-s)*a+s*b for a,b in
                         zip(cert["start_times"], cert["end_times"])]
                    tree = chord_at(cert, s)
                    assert independent_feature(tree, cert["basis"]) == diagonal(h)
                    counts["accepted_spectral_path_points"] += 1
            # Relabeling changes tie refinements and representative choices.
            mapping = dict(enumerate(rng.sample(list(range(n)), n)))
            inverse_mapping = {v: k for k, v in mapping.items()}
            other = flag_certificate(relabel(t, mapping), relabel(r, mapping))
            assert other["attained"] == cert["attained"]
            assert other["squared_lower_bound"] == cert["squared_lower_bound"]
            if cert["attained"]:
                for s in (Q(0), Q(1, 3), Q(1, 2), Q(1)):
                    assert pair_tables(chord_at(cert, s))[0] == pair_tables(
                        relabel(chord_at(other, s), inverse_mapping))[0]
            counts["tied_refinement_checks"] += 1
            # Change the simultaneous basis by an invertible triangular move.
            pairs = [(i, j) for i in range(n-1) for j in range(i+1, n-1)
                     if cert["permutation"][i] <= cert["permutation"][j]]
            if pairs:
                i, j = rng.choice(pairs)
                changed = [list(row) for row in cert["basis"]]
                for row in changed:
                    row[j] += Q(3, 2) * row[i]
                new_cert = {**cert, "basis": changed, "inverse": inverse(changed)}
                for s in probes:
                    h = [(1-s)*a+s*b for a,b in
                         zip(cert["start_times"], cert["end_times"])]
                    assert partition_prefixes(new_cert, h)["valid"] == partition_prefixes(cert, h)["valid"]
                    if cert["attained"]:
                        assert pair_tables(chord_at(new_cert, s))[0] == pair_tables(chord_at(cert, s))[0]
                counts["changed_basis_checks"] += 1
            counts["random_larger_pairs"] += 1
    triples = list(combinations(range(1, 7), 3))
    for a, b, c in triples:
        for d, e, f in triples:
            t = Node(Q(c), (Node(Q(a), (0, 1)), Node(Q(b), (2, 3))))
            r = Node(Q(f), (Node(Q(d), (0, 2)), Node(Q(e), (1, 3))))
            cert = flag_certificate(t, r)
            assert cert["attained"] == (b*(f-d)+e*(c-a) >= c*f-a*d)
            assert cert["squared_lower_bound"] == (a-f)**2+(b-e)**2+(c-d)**2
            counts["quartet_inequality_checks"] += 1
    t = Node(Q(9), (Node(Q(1), (0, 1)), Node(Q(8), (2, 3))))
    r = Node(Q(9), (Node(Q(1), (0, 2)), Node(Q(8), (1, 3))))
    assert not recognize([t, r])["success"]
    cert = flag_certificate(t, r)
    assert cert["attained"] and cert["squared_lower_bound"] == 128
    # An adapted basis does not give a general diagonal retraction.
    # The two endpoints below have diagonal feature matrices in this basis,
    # but the diagonal feature of a third tree is not any valid time tree.
    basis = [list(map(Q, row)) for row in
             [[0, -1, 0, 0], [-1, 0, -1, 0],
              [0, 1, -1, -1], [0, 0, 1, 0]]]
    t = Node(Q(4), (Node(Q(1), (1, 4)),
                   Node(Q(3), (Node(Q(2), (0, 2)), 3))))
    r = Node(Q(4), (Node(Q(2), (Node(Q(1), (2, 4)), 0)),
                   Node(Q(3), (1, 3))))
    third = Node(Q(8), (Node(Q(7), (Node(Q(2),
                 (Node(Q(0), (0, 3)), 1)), 2)), 4))
    assert independent_feature(t, basis) == diagonal(list(map(Q, [1, 2, 3, 4])))
    assert independent_feature(r, basis) == diagonal(list(map(Q, [4, 2, 3, 1])))
    f = independent_feature(third, basis)
    h = [f[i][i] for i in range(4)]
    assert h == [Q(14, 3), Q(13, 3), Q(11, 3), Q(13, 3)]
    test = partition_prefixes({"vertices": list(range(5)),
                              "inverse": inverse(basis)}, h)
    assert not test["valid"] and test["dimension"] == 1 and test["class_count"] == 5
    counts["failed_retraction_counterexamples"] += 1
    result = {"status": "PASS", "arithmetic": "exact rational",
              "counts": counts, "lean_compiled": False, "kernel_checked": False}
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
