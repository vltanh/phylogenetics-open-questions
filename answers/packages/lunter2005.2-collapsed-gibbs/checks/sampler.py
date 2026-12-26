"""Sample a collapsed homology window without drawing any hidden state."""

from collections import defaultdict
from fractions import Fraction as F
from math import lcm


def inverse(matrix):
    size = len(matrix)
    rows = [list(row) + [F(i == j) for j in range(size)] for i, row in enumerate(matrix)]
    for j in range(size):
        pivot = next(i for i in range(j, size) if rows[i][j] != 0)
        rows[j], rows[pivot] = rows[pivot], rows[j]
        denominator = rows[j][j]
        rows[j] = [x / denominator for x in rows[j]]
        for i in range(size):
            if i != j:
                factor = rows[i][j]
                rows[i] = [a - factor * b for a, b in zip(rows[i], rows[j])]
    return tuple(tuple(row[size:]) for row in rows)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def locked_classes(homology, window):
    return frozenset(block for block in homology
                     if any(not (window[row][0] <= offset < window[row][1]) for row, offset in block))


def support(batch):
    return sum(batch)


def row_indices(mask, width):
    return tuple(i for i in range(width) if (mask >> i) & 1)


def categorical(weights, rng):
    base = lcm(*(a.denominator for a in weights))
    tickets = [int(a * base) for a in weights]
    draw = rng.randrange(sum(tickets))
    for i, count in enumerate(tickets):
        if draw < count:
            return i
        draw -= count
    raise AssertionError("unreachable categorical draw")


class CollapsedSampler:
    def __init__(self, stop, arcs, *, row_count=None):
        self.stop = stop
        size = len(stop)
        matrix = [[F(i == j) for j in range(size)] for i in range(size)]
        symbols = defaultdict(list)
        for arc in arcs:
            if arc.batch:
                symbols[arc.batch].append(arc)
            else:
                matrix[arc.source][arc.target] -= arc.mass
        self.closure = inverse(matrix)
        self.symbols = tuple(sorted(symbols.items()))
        self.minimum_rows = max((support(batch).bit_length() for batch in symbols), default=0)
        if row_count is not None and row_count < self.minimum_rows:
            raise ValueError("the row count must include all rows emitted by the model")
        self.row_count = row_count

    def condition(self, words, locked=frozenset()):
        words = tuple(tuple(word) for word in words)
        if len(words) < self.minimum_rows or (self.row_count is not None and len(words) != self.row_count):
            raise ValueError("expected one observed word per model row")
        return Conditional(self, words, locked)

    def gibbs(self, words, current, window, rng):
        words = tuple(tuple(word) for word in words)
        window = tuple(window)
        lengths = tuple(map(len, words))
        if len(window) != len(words) or any(
            not 0 <= lo <= hi <= size for (lo, hi), size in zip(window, lengths)
        ):
            raise ValueError("window bounds must be valid extant residue intervals")
        return self.condition(words, locked_classes(current, window)).sample(rng)


class Conditional:
    def __init__(self, model, words, locked):
        self.model = model
        self.words = words
        self.end = tuple(map(len, words))
        self.start = (0,) * len(words)
        self.locked = {}
        for labels in locked:
            block = frozenset(labels)
            rows = {row for row, _ in block}
            if not block or len(rows) != len(block) or any(
                not 0 <= row < len(words) or not 0 <= offset < self.end[row]
                or (row, offset) in self.locked
                for row, offset in block
            ):
                raise ValueError("locked classes must partition a subset of the observed residues")
            self.locked.update((label, block) for label in block)
        self.edges = {}
        nodes = [self.start]
        seen = {self.start}
        for prefix in nodes:
            outgoing = []
            for batch, arcs in model.symbols:
                blocks = tuple(frozenset((row, prefix[row]) for row in row_indices(mask, len(words)))
                               for mask in batch)
                if any(
                    label[1] >= self.end[label[0]]
                    or (label in self.locked and self.locked[label] != block)
                    for block in blocks for label in block
                ):
                    continue
                active = support(batch)
                destination = tuple(index + ((active >> i) & 1) for i, index in enumerate(prefix))
                edges = tuple((arc.source, arc.target, arc.mass * arc.emission(words, prefix))
                              for arc in arcs)
                if not any(weight for _, _, weight in edges):
                    continue
                outgoing.append((blocks, destination, edges))
                if destination not in seen:
                    seen.add(destination)
                    nodes.append(destination)
            self.edges[prefix] = outgoing

        size = len(model.stop)
        self.suffix = {}
        for prefix in sorted(nodes, key=sum, reverse=True):
            if prefix == self.end:
                raw = model.stop
            else:
                raw = [F(0)] * size
                for _, destination, edges in self.edges[prefix]:
                    suffix = self.suffix[destination]
                    for a, b, weight in edges:
                        raw[a] += weight * suffix[b]
            self.suffix[prefix] = tuple(dot(row, raw) for row in model.closure)

    @property
    def mass(self):
        return self.suffix[self.start][0]

    def choices(self, prefix, forward):
        size = len(self.model.stop)
        closed = tuple(dot(forward, (row[j] for row in self.model.closure)) for j in range(size))
        for blocks, destination, edges in self.edges[prefix]:
            update = [F(0)] * size
            for a, b, weight in edges:
                update[b] += closed[a] * weight
            yield blocks, destination, update, dot(update, self.suffix[destination])

    def sample(self, rng):
        if self.mass == 0:
            raise ValueError("compatible extant data have zero probability")
        prefix, forward = self.start, [F(1)] + [F(0)] * (len(self.model.stop) - 1)
        homology = set()
        while prefix != self.end:
            choices = [entry for entry in self.choices(prefix, forward) if entry[-1] > 0]
            selected = categorical([entry[-1] for entry in choices], rng)
            blocks, prefix, forward, _ = choices[selected]
            homology.update(blocks)
            total = sum(forward)
            forward = [a / total for a in forward]
        return frozenset(homology)

    def all_masses(self):
        """Enumerate the resulting mass by homology, for tiny examples only."""
        observed = defaultdict(F)

        def visit(prefix, forward, blocks):
            if prefix == self.end:
                observed[frozenset(blocks)] += dot(forward, self.suffix[prefix])
                return
            for new_blocks, new_prefix, update, mass in self.choices(prefix, forward):
                if mass > 0:
                    visit(new_prefix, update, blocks + new_blocks)

        visit(self.start, [F(1)] + [F(0)] * (len(self.model.stop) - 1), ())
        return dict(observed)
