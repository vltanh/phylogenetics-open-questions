"""Verify exact forest constructions for Kim and Warnow's loss."""
from fractions import Fraction as Q
from itertools import combinations


def path(graph, i, j, parent=None):
    if i == j:
        return ()
    for v in graph[i]:
        if v != parent:
            rest = path(graph, v, j, i)
            if rest is not None:
                return ((min(i, v), max(i, v)), *rest)
    return None


def forest_graph(n, edges):
    graph = {i: [] for i in range(n)}
    for i, j in edges:
        if path(graph, i, j) is not None:
            return None
        graph[i].append(j)
        graph[j].append(i)
    return graph


def stats(graph, d):
    ans = {}
    for pair in d:
        p = path(graph, *pair)
        ans[pair] = None if p is None else (len(p), sum(d[e] for e in p))
    return ans


def objective(d, fitted, q):
    return max((abs(v - fitted[p]) for p, v in d.items() if min(v, fitted[p]) < q),
               default=Q(0))


def minimum_budget(d, q, paths):
    return max(
        (max(Q(0), min((q - s) / length, (d[p] - s) / (length + 1)))
         for p, values in paths.items() if values is not None and d[p] >= q
         for length, s in [values]), default=Q(0))


def model_distances(graph, d, q, r, delta, paths):
    representative = {}
    for v in graph:
        root = next(i for i in graph if path(graph, v, i) is not None)
        representative[v] = root
    def distance_to_root(v):
        return sum(d[p] + r - 2*delta for p in path(graph, v, representative[v]))
    result = {}
    for p, info in paths.items():
        if info is None:
            i, j = p
            result[p] = 2*q + 2*delta + distance_to_root(i) + distance_to_root(j)
        else:
            length, s = info
            result[p] = s + length*r - 2*delta*(length-1)
    return result


def additive(d, n):
    for a,b,c,e in combinations(range(n), 4):
        sums = sorted((d[a,b]+d[c,e], d[a,c]+d[b,e], d[a,e]+d[b,c]))
        if sums[1] != sums[2]:
            return False
    return True


q = Q(1)
cases = 0
for n in range(2, 6):
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        edges = {pair for j,pair in enumerate(pairs) if mask >> j & 1}
        graph = forest_graph(n, sorted(edges))
        if graph is None:
            continue
        for phase in range(3):
            observed = {pair: (Q(1+(j+phase)%7, 10) if pair in edges else
                               Q(5+(j+phase)%13, 5))
                        for j,pair in enumerate(pairs)}
            paths = stats(graph, observed)
            opt = minimum_budget(observed, q, paths)
            closed_metric = model_distances(graph, observed, q, opt, Q(0), paths)
            assert objective(observed, closed_metric, q) == opt
            assert additive(closed_metric, n)
            # A positive witness just above the infimum.
            r = opt+Q(1,100)
            slack = [Q(1)]
            for p, info in paths.items():
                if p in edges:
                    slack.append((observed[p]+r)/2)
                elif info is not None:
                    length, s = info
                    slack.append((s+length*r-min(q,observed[p]-r))/(2*(length-1)))
            delta = min(slack)/2
            assert delta > 0
            metric = model_distances(graph, observed, q, r, delta, paths)
            assert objective(observed, metric, q) <= r and additive(metric, n)
            cases += 1

d = {(0,1): Q(1), (1,2): Q(1), (0,2): Q(2)}
g = forest_graph(3, [(0,1),(1,2)])
s = stats(g,d)
assert minimum_budget(d,Q(2),s) == 0
assert s[0,2][1] == Q(2)  # The strict far-pair capacity fails at budget zero.
print(f"Verified exact forest fitting on {cases} instances and the unattained-infimum example.")
