"""Exact quasi-natural sum-of-pairs A* and history-conditioned octree bounds."""
from argparse import ArgumentParser
from dataclasses import dataclass, field
from heapq import heappop, heappush
from itertools import combinations, product


def advance(coordinate, mask):
    return tuple(x + ((mask >> i) & 1) for i, x in enumerate(coordinate))


class Problem:
    def __init__(self, rows, substitution, opening, extension, weights=None):
        self.rows = tuple(rows)
        self.goal = tuple(map(len, self.rows))
        self.start = (0,) * len(self.rows)
        self.mask_count = 1 << len(self.rows)
        self.substitution, self.opening, self.extension = substitution, opening, extension
        pairs = tuple(combinations(range(len(self.rows)), 2))
        self.weights = {pair: 1 for pair in pairs} if weights is None else dict(weights)
        if opening < 0 or set(self.weights) != set(pairs) or min(self.weights.values(), default=0) < 0:
            raise ValueError("The opening surcharge and complete pair weights must be nonnegative")
        self.pairs = tuple((i, j, (1 << i) | (1 << j), self.weights[i, j]) for i, j in pairs)

    def restricted(self, group):
        weights = {
            (i, j): self.weights[group[i], group[j]]
            for i, j in combinations(range(len(group)), 2)
        }
        return Problem((self.rows[i] for i in group), self.substitution,
                       self.opening, self.extension, weights)

    def moves(self, coordinate):
        remaining = sum(1 << i for i, x in enumerate(coordinate) if x < self.goal[i])
        mask = remaining
        while mask:
            yield mask, advance(coordinate, mask)
            mask = (mask - 1) & remaining

    def column(self, coordinate, mask):
        base, gaps = 0, []
        for i, j, bits, weight in self.pairs:
            kind = mask & bits
            if kind == bits:
                base += weight * self.substitution(self.rows[i][coordinate[i]],
                                                   self.rows[j][coordinate[j]])
            elif kind:
                base += weight * self.extension
                gaps.append((bits, kind, weight * self.opening))
        return base, gaps

    @staticmethod
    def from_column(previous, base, gaps):
        return base + sum(opening for bits, kind, opening in gaps if (previous & bits) != kind)

    def step(self, coordinate, previous, mask):
        return self.from_column(previous, *self.column(coordinate, mask))

    def suffix_values(self, coordinate, lookup):
        if coordinate == self.goal:
            return (0,) * self.mask_count
        best = [None] * self.mask_count
        for mask, successor in self.moves(coordinate):
            base, gaps = self.column(coordinate, mask)
            base += lookup(successor)[mask]
            for previous in range(self.mask_count):
                value = self.from_column(previous, base, gaps)
                if best[previous] is None or value < best[previous]:
                    best[previous] = value
        return tuple(best)


def dense_suffix(problem):
    table = {}
    for coordinate in product(*(range(n, -1, -1) for n in problem.goal)):
        table[coordinate] = problem.suffix_values(coordinate, table.__getitem__)
    return table


@dataclass
class Block:
    low: tuple
    high: tuple
    halo: dict = field(default_factory=dict)
    children: list | None = None
    selected: "Block | None" = None
    table: dict | None = None

    def contains(self, coordinate):
        return all(a <= p <= b for p, a, b in zip(coordinate, self.low, self.high))

    def small(self, side):
        return all(b - a + 1 <= side for a, b in zip(self.low, self.high))

    def forget_interior(self):
        self.children, self.selected, self.table = None, None, None


class Octree:
    def __init__(self, problem, leaf_side=3):
        if len(problem.rows) != 3 or leaf_side < 1:
            raise ValueError("An octree needs three sequences and a positive leaf side")
        self.problem = problem
        self.root = Block(problem.start, problem.goal)
        self.leaf_side = leaf_side
        self.recomputed_cells = 0
        self.splits = 0

    @staticmethod
    def halves(lo, hi):
        middle = (lo + hi) // 2
        yield lo, middle
        if middle < hi:
            yield middle + 1, hi

    def outer_cells(self, block):
        """Enumerate the upper shell, with corner and edge cells counted once."""
        for axis in range(3):
            if block.high[axis] == self.problem.goal[axis]:
                continue
            ranges = []
            for j, (lo, hi, last) in enumerate(zip(block.low, block.high, self.problem.goal)):
                if j == axis:
                    ranges.append(range(hi + 1, hi + 2))
                else:
                    ranges.append(range(lo, min(hi + (j > axis), last) + 1))
            yield from product(*ranges)

    def sweep(self, block, keep):
        """Regenerate a block from its exact halo using two coordinate planes."""
        lo, hi = block.low, block.high
        above = {}
        ranges = [range(hi[j], lo[j] - 1, -1) for j in (1, 2)]
        for i in range(hi[0], lo[0] - 1, -1):
            plane = {}

            def lookup(coordinate):
                if not block.contains(coordinate):
                    return block.halo[coordinate]
                a, b, c = coordinate
                return (plane if a == i else above)[b, c]

            for j, k in product(*ranges):
                coordinate = i, j, k
                values = self.problem.suffix_values(coordinate, lookup)
                plane[j, k] = values
                keep(coordinate, values)
                self.recomputed_cells += 1
            above = plane

    def split(self, block):
        children = []
        pending = {}
        for bounds in product(*(self.halves(lo, hi) for lo, hi in zip(block.low, block.high))):
            low, high = map(tuple, zip(*bounds))
            child = Block(low, high)
            children.append(child)
            for coordinate in self.outer_cells(child):
                if block.contains(coordinate):
                    pending.setdefault(coordinate, []).append(child)
                else:
                    child.halo[coordinate] = block.halo[coordinate]

        def keep(coordinate, values):
            for child in pending.get(coordinate, ()):
                child.halo[coordinate] = values

        self.sweep(block, keep)
        self.splits += 1
        return children

    def values(self, coordinate):
        block = self.root
        if not block.contains(coordinate):
            raise ValueError("Octree query is outside its suffix lattice")
        while not block.small(self.leaf_side):
            if block.children is None:
                block.children = self.split(block)
            child = next(child for child in block.children if child.contains(coordinate))
            if block.selected is not child:
                if block.selected is not None:
                    block.selected.forget_interior()
                block.selected = child
            block = child
        if block.table is None:
            block.table = {}
            self.sweep(block, block.table.__setitem__)
        return block.table[coordinate]

    def retained_cells(self):
        """Count occupied cell entries after a query, including copied halos."""
        total = 0
        block = self.root
        while block is not None:
            if block.children is not None:
                total += sum(len(child.halo) for child in block.children)
            if block.table is not None:
                total += len(block.table)
            block = block.selected
        return total


class ProjectedBound:
    def __init__(self, problem, triples=(), leaf_side=3):
        groups = []
        used = set()
        self.octrees = []
        for triple in triples:
            group = tuple(sorted(triple))
            if (len(set(group)) != 3 or len(group) != 3 or
                    group[0] < 0 or group[-1] >= len(problem.rows)):
                raise ValueError("Triples need three distinct in-range rows")
            edges = set(combinations(group, 2))
            if used & edges:
                raise ValueError("Triples must not share a pair")
            used.update(edges)
            tree = Octree(problem.restricted(group), leaf_side)
            groups.append((group, tree.values))
            self.octrees.append(tree)
        for group in problem.weights:
            if group not in used:
                groups.append((group, dense_suffix(problem.restricted(group)).__getitem__))
        self.groups = groups

    def __call__(self, coordinate, previous):
        return sum(
            lookup(tuple(coordinate[i] for i in group))[
                sum(((previous >> i) & 1) << j for j, i in enumerate(group))
            ]
            for group, lookup in self.groups
        )


def astar(problem, bound):
    start = problem.start, 0
    queue = [(bound(*start), 0, 0, start)]
    best = {start: 0}
    parent = {}
    while queue:
        _, _, score, state = heappop(queue)
        if score != best[state]:
            continue
        coordinate, previous = state
        if coordinate == problem.goal:
            trace = []
            while state != start:
                trace.append(state[1])
                state = parent[state]
            return score, tuple(reversed(trace))
        for mask, successor in problem.moves(coordinate):
            next_state = successor, mask
            value = score + problem.step(coordinate, previous, mask)
            if next_state not in best or value < best[next_state]:
                best[next_state] = value
                parent[next_state] = state
                heappush(queue, (value + bound(*next_state), sum(successor), value, next_state))
    raise AssertionError("Every input has at least one complete alignment")


def render(rows, path):
    indices = [0] * len(rows)
    output = [[] for _ in rows]
    for mask in path:
        for i, row in enumerate(rows):
            letter = mask >> i & 1
            output[i].append(row[indices[i]] if letter else "-")
            indices[i] += letter
    return tuple("".join(row) for row in output)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("rows", nargs="+")
    parser.add_argument("--match", type=int, default=0)
    parser.add_argument("--mismatch", type=int, default=3)
    parser.add_argument("--opening", type=int, default=5, help="surcharge above a gap column")
    parser.add_argument("--extension", type=int, default=1, help="cost for every gap column")
    parser.add_argument("--triplet", action="append", metavar="I,J,K", help="zero-based row indices")
    parser.add_argument("--leaf-side", type=int, default=3)
    args = parser.parse_args()
    if any("-" in row for row in args.rows):
        parser.error("Expected ungapped input rows")
    default = ["0,1,2"] if len(args.rows) >= 3 else []
    triples = [tuple(map(int, s.split(","))) for s in (args.triplet or default)]
    problem = Problem(args.rows, lambda x, y: args.match if x == y else args.mismatch,
                      args.opening, args.extension)
    bound = ProjectedBound(problem, triples, args.leaf_side)
    score, path = astar(problem, bound)
    print(score, *render(args.rows, path), sep="\n")


if __name__ == "__main__":
    main()
