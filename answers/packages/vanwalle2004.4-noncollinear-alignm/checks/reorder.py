"""Waypoint-guided local alignment and order-free domain selection for Align-m P2M."""

import argparse
from bisect import bisect_right
from collections import defaultdict, deque
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from heapq import heappop, heappush
from itertools import combinations, count
import json
from pathlib import Path


@dataclass(frozen=True)
class Block:
    x: tuple
    y: tuple
    value: Q
    pairs: tuple
    operations: str


def interval(raw, length):
    """An indexed input interval uses inclusive one-based coordinates."""
    left, right = raw
    if type(left) is not int or type(right) is not int or not 1 <= left <= right <= length:
        raise ValueError("An interval must give two valid inclusive, one-based coordinates")
    return left - 1, right


def adjacent_disjoint(ranges):
    ends = sorted(ranges)
    return all(a[1] <= b[0] for a, b in zip(ends, ends[1:]))


def waypoint_scores(columns, names, sequences, ceiling):
    guided = defaultdict(dict)
    index = {name: j for j, name in enumerate(names)}
    for column in columns:
        positions = column["positions"]
        for name, pos in positions.items():
            if name not in index or type(pos) is not int or not 1 <= pos <= len(sequences[name]):
                raise ValueError("Waypoint coordinates must refer to supplied, one-based residues")
        score = Q(column["score"])
        if score <= 0:
            continue
        cap = min(ceiling, len(names) * score)
        for a, b in combinations(sorted(positions, key=index.get), 2):
            ij = positions[a] - 1, positions[b] - 1
            prior = guided[a, b].get(ij)
            guided[a, b][ij] = cap if prior is None else max(cap, prior)
    return guided


class TraceGrid:
    """Affine paths start/end at a match. Fixed starts provide every exact span."""

    def __init__(self, weights, x, y, opening, extension, fixed_start=False):
        self.x, self.y = x, y
        self.data = {}
        self.ends = []

        def put(state, options, bonus):
            choices = [(self.data[p][0], p) for p in options if p in self.data]
            if choices:
                value, previous = max(choices, key=lambda item: item[0])
                self.data[state] = (value + bonus, previous)

        for i in range(x[0], x[1]):
            for j in range(y[0], y[1]):
                match = i, j, "M"
                add = weights(i, j)
                before = [(i - 1, j - 1, op) for op in "MXY"]
                put(match, before, add)
                if (not fixed_start or (i, j) == (x[0], y[0])) and (
                        match not in self.data or self.data[match][0] < add):
                    self.data[match] = (add, None)
                if match in self.data and self.data[match][0] > 0:
                    self.ends.append(match)
                for op, earlier in (("X", (i - 1, j)), ("Y", (i, j - 1))):
                    state = i, j, op
                    before = [(earlier + (code,), penalty)
                              for code, penalty in (("M", opening), (op, extension))]
                    choices = [(self.data[p][0] - cost, p) for p, cost in before if p in self.data]
                    if choices:
                        self.data[state] = max(choices, key=lambda item: item[0])

    def block(self, end):
        value = self.data[end][0]
        path = []
        current = end
        while current is not None:
            path.append(current)
            current = self.data[current][1]
        path.reverse()
        start = path[0]
        return Block((start[0], end[0] + 1), (start[1], end[1] + 1), value,
                     tuple((i, j) for i, j, state in path if state == "M"),
                     "".join(state for _, _, state in path))

    def best(self):
        if not self.ends:
            return None
        end = max(self.ends, key=lambda state: self.data[state][0])
        return self.block(end)


def candidates(weights, nx, ny, opening, extension, max_span, min_span=1, min_score=0):
    """Every positive best-score block with admissible exact spans, without seed pruning."""
    for i in range(nx):
        for j in range(ny):
            grid = TraceGrid(weights, (i, min(i + max_span, nx)), (j, min(j + max_span, ny)),
                             opening, extension, fixed_start=True)
            for end in grid.ends:
                if min(end[0] - i, end[1] - j) + 1 >= min_span and grid.data[end][0] >= min_score:
                    yield grid.block(end)


def maximum_assignment(weights):
    """Maximum weight partial bipartite assignment via dense Hungarian potentials."""
    rows, columns = len(weights), len(weights[0]) if weights else 0
    n = max(rows, columns)
    if not n:
        return ()
    cost = [[-max(0, weights[i][j]) if i < rows and j < columns else 0
             for j in range(n)] for i in range(n)]
    u, v, match, previous = [0] * (n + 1), [0] * (n + 1), [0] * (n + 1), [0] * (n + 1)
    for i in range(1, n + 1):
        match[0] = i
        j = 0
        slack, seen = [None] * (n + 1), [False] * (n + 1)
        while True:
            seen[j] = True
            row = match[j]
            delta, next_j = None, 0
            for k in range(1, n + 1):
                if seen[k]:
                    continue
                reduced = cost[row - 1][k - 1] - u[row] - v[k]
                if slack[k] is None or reduced < slack[k]:
                    slack[k], previous[k] = reduced, j
                if delta is None or slack[k] < delta:
                    delta, next_j = slack[k], k
            for k in range(n + 1):
                if seen[k]:
                    u[match[k]] += delta
                    v[k] -= delta
                else:
                    slack[k] -= delta
            j = next_j
            if match[j] == 0:
                break
        while j:
            earlier = previous[j]
            match[j] = match[earlier]
            j = earlier
    return tuple((i - 1, j - 1) for j, i in enumerate(match[1:], 1)
                 if 1 <= i <= rows and j <= columns and weights[i - 1][j - 1] > 0)


def select_domains(weights, dx, dy, opening, extension):
    if not adjacent_disjoint(dx) or not adjacent_disjoint(dy):
        raise ValueError("Presegmented domains must be disjoint in each sequence")
    blocks = [[TraceGrid(weights, x, y, opening, extension).best() for y in dy] for x in dx]
    assignment = maximum_assignment([[hit.value if hit else 0 for hit in row] for row in blocks])
    return tuple(blocks[i][j] for i, j in assignment)


def overlap(a, b):
    return a[0] < b[1] and b[0] < a[1]


def conflicts(a, b):
    return overlap(a.x, b.x) or overlap(a.y, b.y)


def weighted_intervals(hits, field):
    ordered = sorted((getattr(hit, field), hit.value) for hit in hits)
    ordered.sort(key=lambda item: item[0][1])
    right_end = [span[1] for span, _ in ordered]
    best = [Q(0)]
    for i, (span, weight) in enumerate(ordered):
        last = bisect_right(right_end, span[0], 0, i)
        best.append(max(best[-1], weight + best[last]))
    return best[-1]


def indices(bits):
    while bits:
        next_bit = bits & -bits
        yield next_bit.bit_length() - 1
        bits ^= next_bit


@dataclass(frozen=True)
class Packing:
    blocks: tuple
    upper: Q
    nodes: int

    @property
    def lower(self):
        return sum((hit.value for hit in self.blocks), Q(0))


def pack(blocks, budget=None):
    """Any budget gives an exact achievable weight and an upper bound."""
    if budget is not None and budget < 0:
        raise ValueError("Use a nonnegative search budget")
    blocks = tuple(hit for hit in blocks if hit.value > 0)
    if not blocks:
        return Packing((), Q(0), 0)
    n = len(blocks)
    adjacent = [0] * n
    for i, j in combinations(range(n), 2):
        if conflicts(blocks[i], blocks[j]):
            adjacent[i] |= 1 << j
            adjacent[j] |= 1 << i

    @cache
    def upper_bound(available):
        hits = tuple(blocks[i] for i in indices(available))
        return min(weighted_intervals(hits, "x"), weighted_intervals(hits, "y"))

    priority = sorted(range(n), key=lambda i: blocks[i].value, reverse=True)
    found, found_value = 0, Q(0)
    for i in priority:
        if not found & adjacent[i]:
            found |= 1 << i
            found_value += blocks[i].value
    serial = count()
    queue = []

    def enqueue(allowed, chosen, value):
        nonlocal found, found_value
        if not allowed:
            if value > found_value:
                found, found_value = chosen, value
            return
        bound = value + upper_bound(allowed)
        if bound > found_value:
            heappush(queue, (-bound, next(serial), allowed, chosen, value))

    enqueue((1 << n) - 1, 0, Q(0))
    nodes = 0
    while queue and (budget is None or nodes < budget):
        negative, _, allowed, chosen, value = heappop(queue)
        if -negative <= found_value:
            break
        nodes += 1
        i = max(indices(allowed), key=lambda j: ((allowed & adjacent[j]).bit_count(), blocks[j].value))
        rest = allowed ^ (1 << i)
        enqueue(rest, chosen, value)
        enqueue(rest & ~adjacent[i], chosen | (1 << i), value + blocks[i].value)
    limit = max(found_value, -queue[0][0]) if queue else found_value
    return Packing(tuple(blocks[i] for i in indices(found)), limit, nodes)


def assemble(sequences, records):
    """Test all correspondences for residue uniqueness and common column order."""
    vertices = tuple((name, i) for name, seq in sequences.items() for i in range(len(seq)))
    parents = {v: v for v in vertices}
    ranks = dict.fromkeys(vertices, 0)

    def representative(v):
        while parents[v] != v:
            parents[v] = parents[parents[v]]
            v = parents[v]
        return v

    for a, b, hits in records:
        for block in hits:
            for i, j in block.pairs:
                x, y = representative((a, i)), representative((b, j))
                if x != y:
                    if ranks[x] < ranks[y]:
                        x, y = y, x
                    parents[y] = x
                    if ranks[x] == ranks[y]:
                        ranks[x] += 1
    columns = defaultdict(list)
    for v in vertices:
        columns[representative(v)].append(v)
    conflicts = [key for key, col in columns.items() if len({name for name, _ in col}) != len(col)]
    if conflicts:
        return {"residue_unique": False, "collinear": None, "conflicting_columns": len(conflicts)}
    arcs = defaultdict(set)
    indegrees = dict.fromkeys(columns, 0)
    for name, seq in sequences.items():
        for i in range(len(seq) - 1):
            a, b = representative((name, i)), representative((name, i + 1))
            if b not in arcs[a]:
                indegrees[b] += 1
                arcs[a].add(b)
    ready = deque(key for key in indegrees if indegrees[key] == 0)
    visited = 0
    while ready:
        key = ready.popleft()
        visited += 1
        for nxt in arcs[key]:
            indegrees[nxt] -= 1
            if not indegrees[nxt]:
                ready.append(nxt)
    return {"residue_unique": True, "collinear": visited == len(columns),
            "aligned_columns": sum(len(col) > 1 for col in columns.values())}


def native_file(records, names):
    lines = ["ALIGNM", *(f">{name}" for name in names)]
    for a, b, blocks in records:
        pairs = sorted((i + 1, j + 1) for hit in blocks for i, j in hit.pairs)
        if pairs:
            lines.append(f">{a} {b}")
            lines.append(" ".join(str(i) for i, _ in pairs))
            lines.append(" ".join(str(j) for _, j in pairs))
            lines.append(" ".join("1" for _ in pairs))
    return "\n".join(lines) + "\n"


def read_matrix(path):
    lines = [line.split() for line in path.read_text().splitlines()
             if line.strip() and not line.lstrip().startswith("#")]
    if not lines:
        raise ValueError("The matrix is empty")
    alphabet, rows = lines[0], lines[1:]
    if (len(set(alphabet)) != len(alphabet) or len(rows) != len(alphabet)
            or {row[0] for row in rows} != set(alphabet)
            or any(len(row) != len(alphabet) + 1 for row in rows)):
        raise ValueError("The matrix must be a square BLAST-format substitution table")
    return {(row[0], a): Q(weight) for row in rows for a, weight in zip(alphabet, row[1:])}


def run(spec, matrix, budget):
    if budget is not None and budget < 0:
        raise ValueError("Use a nonnegative search budget")
    sequences = {name: word.upper() for name, word in spec["sequences"].items()}
    names = tuple(sequences)
    if len(names) < 2 or any(not name or any(c.isspace() for c in name) or name.startswith(">")
                             for name in names):
        raise ValueError("Supply at least two valid Align-m sequence names")
    letters = set("".join(sequences.values()))
    if matrix is None:
        matrix = {(a, b): Q(spec.get("match", 3) if a == b else spec.get("mismatch", -4))
                  for a in letters for b in letters}
    if not letters or any((a, b) not in matrix for a in letters for b in letters):
        raise ValueError("The substitution matrix must cover the residues in the supplied sequences")
    opening, extension = Q(spec.get("opening", 12)), Q(spec.get("extension", 2))
    if min(opening, extension) < 0:
        raise ValueError("Gap costs must be nonnegative")
    guiding = waypoint_scores(spec.get("waypoints", ()), names, sequences, max(matrix.values()))
    domains = spec.get("domains")
    if domains is not None:
        if set(domains) != set(names):
            raise ValueError("Every sequence needs an explicit domain list")
        domains = {label: [interval(span, len(sequences[label])) for span in spans]
                   for label, spans in domains.items()}
    else:
        max_span = spec.get("max_span")
        min_span = spec.get("min_span", 1)
        if type(max_span) is not int or type(min_span) is not int or not 1 <= min_span <= max_span:
            raise ValueError("Provide positive min_span and max_span limits for candidate generation")
    records, results = [], []
    lower, upper = Q(0), Q(0)
    for a, b in combinations(names, 2):
        x, y = sequences[a], sequences[b]
        pair_guides = guiding[a, b]

        def weight(i, j):
            return pair_guides.get((i, j), matrix[x[i], y[j]])

        if domains is not None:
            hits = select_domains(weight, domains[a], domains[b], opening, extension)
            fit = Packing(hits, sum((hit.value for hit in hits), Q(0)), 0)
        else:
            hits = candidates(weight, len(x), len(y), opening, extension,
                              max_span, min_span, Q(spec.get("min_score", 0)))
            fit = pack(hits, budget)
        records.append((a, b, fit.blocks))
        lower += fit.lower
        upper += fit.upper
        results.append({"pair": [a, b], "lower": str(fit.lower), "upper": str(fit.upper),
                        "expanded": fit.nodes, "optimal": fit.lower == fit.upper,
                        "blocks": [{"x": [hit.x[0] + 1, hit.x[1]], "y": [hit.y[0] + 1, hit.y[1]],
                                    "trace": hit.operations, "score": str(hit.value)}
                                   for hit in fit.blocks]})
    assembly = assemble(sequences, records)
    compatible = assembly["residue_unique"]
    joint = {"lower": str(lower) if compatible else None, "upper": str(upper),
             "optimal": compatible and lower == upper}
    return native_file(records, names), {"pairs": results, "assembly": assembly, "joint_score": joint}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--matrix", type=Path, help="Use a BLAST-style substitution table")
    parser.add_argument("--output", type=Path, required=True, help="Write a new native ALIGNM file")
    parser.add_argument("--budget", type=int)
    args = parser.parse_args()
    try:
        spec = json.loads(args.input.read_text(), parse_float=Q)
        output, summary = run(spec, read_matrix(args.matrix) if args.matrix else None, args.budget)
        with args.output.open("x") as stream:
            stream.write(output)
    except (ValueError, KeyError, OSError) as error:
        parser.error(str(error))
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
