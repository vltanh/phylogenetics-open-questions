"""Exact-arithmetic specification of a one-matrix BioNJ reduction and both filters."""

from collections import defaultdict
from fractions import Fraction
from heapq import heapify, heappop, heappush
from itertools import combinations


class FilterIndex:
    """Distance bins and frozen Q heaps. Stable IDs determine score ties."""

    def __init__(self, nodes, distances, rows, bin_count):
        self.bin_count = bin_count
        self.reset(nodes, distances, rows)

    def reset(self, nodes, distances, rows):
        taxa = sorted(nodes, key=lambda a: (rows[a], a))
        self.bins = {a: i*self.bin_count//len(taxa) for i, a in enumerate(taxa)}
        self.by_distance = defaultdict(list)
        self.snapshots = []
        self.since_reset = 0
        self.interval = max(1, len(taxa)//2)
        for a, b in combinations(sorted(taxa), 2):
            self.add_pair(a, b, distances[a][b])

    def add_pair(self, a, b, distance):
        group = tuple(sorted((self.bins[a], self.bins[b])))
        heappush(self.by_distance[group], (distance, min(a, b), max(a, b)))

    def join(self, new, survivors, distances, rows):
        self.since_reset += 1
        if self.since_reset >= self.interval:
            self.reset(survivors, distances, rows)
        else:
            retained = survivors - {new}
            nearest = min(retained, key=lambda a: (abs(rows[a] - rows[new]), a))
            self.bins[new] = self.bins[nearest]
            for a in retained:
                self.add_pair(a, new, distances[a][new])

    def minimum(self, active, distances, rows):
        m = len(active)
        best = None
        candidates = []
        calls = 0

        def measure(a, b, d):
            nonlocal best, calls
            calls += 1
            score = (m-2)*d-rows[a]-rows[b]
            key = (score, a, b)
            if best is None or key < best:
                best = key
            candidates.append(key)

        nonempty = []
        for old_m, frozen_rows, heap in reversed(self.snapshots):
            scale = Fraction(m-2, old_m-2)
            offsets = sorted(scale*frozen_rows[a]-rows[a] for a in active if a in frozen_rows)
            if len(offsets) < 2:
                continue
            bound = offsets[0]+offsets[1]
            while heap:
                q, a, b = heap[0]
                if a not in active or b not in active:
                    heappop(heap)
                    continue
                if best is not None and scale*q + bound > best[0]:
                    break
                heappop(heap)
                measure(a, b, distances[a][b])
            if heap:
                nonempty.append((old_m, frozen_rows, heap))
        self.snapshots = list(reversed(nonempty))

        maxima = {}
        for a in active:
            group = self.bins[a]
            maxima[group] = max(maxima.get(group, rows[a]), rows[a])
        for (i, j), heap in self.by_distance.items():
            while heap:
                d, a, b = heap[0]
                if a not in active or b not in active:
                    heappop(heap)
                    continue
                lower = (m-2)*d-maxima[i]-maxima[j]
                if best is not None and lower > best[0]:
                    break
                heappop(heap)
                measure(a, b, d)
        heapify(candidates)
        self.snapshots.append((m, {a: rows[a] for a in active}, candidates))
        return best, calls


def bionj(matrix, filtered=True, offset=True, bin_count=20):
    """Return unrooted edges, merge trace, and number of visited Q scores."""
    n = len(matrix)
    d = [list(map(Fraction, row)) + [0]*n for row in matrix] + [[0]*(2*n) for _ in range(n)]
    if not offset:
        variance = [row[:] for row in d]
    rows = [sum(row) for row in d]
    s = [0]*(2*n)
    active = set(range(n))
    index = FilterIndex(active, d, rows, bin_count) if filtered else None
    edges, trace = [], []
    calls = 0
    while len(active) > 3:
        m = len(active)
        if filtered:
            (score, a, b), cost = index.minimum(active, d, rows)
            calls += cost
        else:
            score, a, b = min(((m-2)*d[a][b]-rows[a]-rows[b], a, b)
                              for a, b in combinations(sorted(active), 2))
            calls += m*(m-1)//2
        middle = n + len(trace)
        first = (d[a][b] + (rows[a]-rows[b])/(m-2)) / 2
        second = d[a][b] - first
        active.remove(a)
        active.remove(b)
        if offset:
            value = d[a][b]+s[a]+s[b]
            diff = rows[b]-rows[a]+(m-2)*(s[b]-s[a])
        else:
            value = variance[a][b]
            diff = sum(variance[b][x]-variance[a][x] for x in active)
        weight = Fraction(1,2) if value == 0 else min(1,max(0,Fraction(1,2)+diff/(2*(m-2)*value)))
        trace.append((a, b, score, weight))
        edges.extend([(middle, a, first), (middle, b, second)])
        complement = 1-weight
        correction = weight*complement*value
        if offset:
            s[middle] = weight*(s[a]+first)+complement*(s[b]+second)-correction
        for x in active:
            distance = weight*(d[a][x]-first)+complement*(d[b][x]-second)
            d[x][middle] = d[middle][x] = distance
            rows[x] += distance-d[x][a]-d[x][b]
            rows[middle] += distance
            if not offset:
                variance[x][middle] = variance[middle][x] = (
                    weight*variance[a][x]+complement*variance[b][x]-correction)
        active.add(middle)
        if index is not None and len(active) > 3:
            index.join(middle, active, d, rows)
    a, b, c = sorted(active)
    middle = n+len(trace)
    for x, y, z in [(a,b,c),(b,a,c),(c,a,b)]:
        edges.append((middle, x, (d[x][y]+d[x][z]-d[y][z])/2))
    return edges, trace, calls
