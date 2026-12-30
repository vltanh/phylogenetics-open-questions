#!/usr/bin/env python3
"""Independent exact checks on literal binary rooted DAGs and finite RM laws."""
from fractions import Fraction as Q
from itertools import combinations, product
import json


def children(parents):
    out = {u: [] for u in parents}
    for v, ps in parents.items():
        for u in ps:
            out[u].append(v)
    return out


def check_domain(parents, root):
    """Linear local decision, returning an explicit failing switching if needed.

    Input is a valid binary rooted DAG. Vertex names need not be topological.
    """
    out = children(parents)
    for v in out[root]:
        if len(parents[v]) != 1:
            c = {z: ps[0] for z, ps in parents.items() if z != root}
            c[v] = next(u for u in parents[v] if u != root)
            return False, {"vertex": root, "choice": c, "kind": "root"}
    for u in parents:
        if u != root and out[u] and all(len(parents[v]) != 1 for v in out[u]):
            c = {z: next((w for w in ps if w != u), ps[0])
                 for z, ps in parents.items() if z != root}
            return False, {"vertex": u, "choice": c, "kind": "internal"}
    return True, None


def switchings(parents, root):
    vs = [v for v in parents if v != root]
    return [dict(zip(vs, xs)) for xs in product(*(parents[v] for v in vs))]


def x_tree_degrees(parents, root, c):
    out = children(parents)
    deg = {u: int(u != root) for u in parents}
    for u in c.values():
        deg[u] += 1
    return all(deg[u] == 1 if not out[u] else deg[u] in (2, 3) for u in parents)


def networks(n):
    choices = [[p for k in (1, 2) for p in combinations(range(v), k)]
               for v in range(1, n)]
    for ps in product(*choices):
        P = {0: (), **{v: tuple(p) for v, p in enumerate(ps, 1)}}
        out = children(P)
        if len(out[0]) != 2:
            continue
        if any((len(out[v]) != 1 if len(P[v]) == 2 else len(out[v]) not in (0, 2))
               for v in range(1, n)):
            continue
        yield P


def site_laws(parents, root, leaves, mu=Q(1, 5)):
    vertices = list(parents)
    switches = switchings(parents, root)
    patterns = list(product(range(2), repeat=len(leaves)))
    result = []
    for c in switches:
        table = {a: Q(0) for a in patterns}
        for values in product(range(2), repeat=len(vertices)):
            x = dict(zip(vertices, values))
            p = Q(1, 2)
            for v, u in c.items():
                p *= 1 - mu if x[u] == x[v] else mu
            table[tuple(x[v] for v in leaves)] += p
        assert sum(table.values()) == 1
        result.append(table)
    return switches, result


def rm_kernel(parents, switches, p=Q(1, 7)):
    r = sum(len(ps) == 2 for ps in parents.values())
    ans = []
    for a in switches:
        row = []
        for b in switches:
            d = sum(a[v] != b[v] for v in a)
            row.append(p**d * (1 - p)**(r - d))
        assert sum(row) == 1
        ans.append(row)
    return ans


def word_law(emissions, T, word):
    k = len(emissions)
    if not word:
        return Q(1)
    z = [Q(1, k) * emissions[s][word[0]] for s in range(k)]
    for a in word[1:]:
        z = [sum(z[s] * T[s][t] for s in range(k)) * emissions[t][a]
             for t in range(k)]
    return sum(z)


def direct_word_law(emissions, T, word):
    k = len(emissions)
    if not word:
        return Q(1)
    total = Q(0)
    for path in product(range(k), repeat=len(word)):
        p = Q(1, k)
        for i, a in enumerate(word):
            p *= emissions[path[i]][a]
            if i:
                p *= T[path[i - 1]][path[i]]
        total += p
    return total


def main():
    graph_count = switching_count = bad_count = 0
    good_graphs = []
    shape_counts = {}
    for n in range(3, 8):
        shape_counts[n] = 0
        for P in networks(n):
            graph_count += 1
            shape_counts[n] += 1
            good, cert = check_domain(P, 0)
            switches = switchings(P, 0)
            switching_count += len(switches)
            literal = all(x_tree_degrees(P, 0, c) for c in switches)
            assert good == literal
            if not good:
                bad_count += 1
                assert all(c in P[v] for v, c in cert["choice"].items())
                assert not x_tree_degrees(P, 0, cert["choice"])
            else:
                good_graphs.append(P)
    with_reticulations = [P for P in good_graphs if any(len(ps) == 2 for ps in P.values())]
    without_reticulations = [P for P in good_graphs if all(len(ps) < 2 for ps in P.values())]
    fixtures = with_reticulations[:12] + without_reticulations[:8]
    assert with_reticulations
    words = site_entries = 0
    for P in fixtures:
        vertices = list(P)
        perm = dict(zip(vertices, reversed(vertices)))
        QP = {perm[v]: tuple(sorted(perm[u] for u in ps)) for v, ps in P.items()}
        leaves = [v for v, vs in children(P).items() if not vs]
        ss, E = site_laws(P, 0, leaves)
        ts, F = site_laws(QP, perm[0], [perm[v] for v in leaves])
        mapping = []
        for c in ss:
            moved = {perm[v]: perm[u] for v, u in c.items()}
            j = ts.index(moved)
            mapping.append(j)
        T, U = rm_kernel(P, ss), rm_kernel(QP, ts)
        assert len(set(mapping)) == len(ss)
        for i, j in enumerate(mapping):
            assert E[i] == F[j]
            site_entries += len(E[i])
            for k, l in enumerate(mapping):
                assert T[i][k] == U[j][l]
        patterns = list(E[0])
        for length in range(4):
            for word in product(patterns, repeat=length):
                p = word_law(E, T, word)
                assert p == word_law(F, U, word)
                assert p == direct_word_law(E, T, word)
                words += 1
    report = {"binary_rooted_DAGs": graph_count,
              "graphs_by_vertex_count": shape_counts,
              "switchings": switching_count,
              "explicit_failure_certificates": bad_count,
              "RM_network_relabelings": len(fixtures),
              "RM_reticulate_network_relabelings": min(12, len(with_reticulations)),
              "exact_site_entries": site_entries,
              "exact_word_probabilities": words,
              "arithmetic": "fractions.Fraction; no floating point",
              "lean_compiled": False}
    print(json.dumps(report, indent=2))
    return report


if __name__ == "__main__":
    main()
