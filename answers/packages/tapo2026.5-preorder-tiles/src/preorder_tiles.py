"""Stable-slot preorder tiles and interval scheduling for old BME cells."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction


@dataclass
class Block:
    identifier: int
    ordered: list


class PreorderMatrix:
    """One value per pair. Each logical tile occupies its own cache line."""

    def __init__(self, capacity):
        if capacity < 2:
            raise ValueError("tile side needs at least two slots")
        self.capacity = capacity
        self.blocks = [Block(0, [])]
        self.position = {}
        self.tiles = {}
        self.next_id = 1
        self.moves = 0
        self.split_reads = 0
        self.split_writes = 0

    def layout(self):
        return [node for block in self.blocks for node in block.ordered]

    def coordinate(self, a, b, prior=None):
        pap = prior[a] if prior is not None and a in prior else self.position[a]
        pbp = prior[b] if prior is not None and b in prior else self.position[b]
        (first, row), (second, col) = sorted((pap, pbp))
        return (first, second), row * self.capacity + col

    def put(self, a, b, value):
        key, index = self.coordinate(a, b)
        if key not in self.tiles:
            self.tiles[key] = [None] * (self.capacity ** 2)
        self.tiles[key][index] = value

    def get(self, a, b):
        key, index = self.coordinate(a, b)
        return self.tiles[key][index]

    def split(self, index):
        original = self.blocks[index]
        before = list(self.blocks)
        old_order = original.ordered
        old_pos = {v: self.position[v] for v in old_order}
        middle = len(old_order) // 2
        original.ordered = old_order[:middle]
        created = Block(self.next_id, old_order[middle:])
        self.next_id += 1
        self.blocks.insert(index + 1, created)
        for block in (original, created):
            for slot, node in enumerate(block.ordered):
                self.position[node] = (block.identifier, slot)
        for neighbor in before:
            key = tuple(sorted((original.identifier, neighbor.identifier)))
            stored = self.tiles.pop(key, None)
            if stored is None:
                continue
            self.split_reads += 1
            counterpart = old_order if neighbor is original else neighbor.ordered
            written = set()
            for a in old_order:
                for b in counterpart:
                    if neighbor is original and a >= b:
                        continue
                    _, old_offset = self.coordinate(a, b, old_pos)
                    value = stored[old_offset]
                    if value is not None:
                        self.put(a, b, value)
                        written.add(self.coordinate(a, b)[0])
                        self.moves += 1
            self.split_writes += len(written)

    def insert(self, node, rank):
        """Insert one node into preorder, keeping all other nodes in order."""
        for index, block in enumerate(self.blocks):
            if rank <= len(block.ordered):
                break
            rank -= len(block.ordered)
        if len(block.ordered) == self.capacity:
            self.split(index)
            if rank > len(block.ordered):
                rank -= len(block.ordered)
                block = self.blocks[index + 1]
        used = {self.position[v][1] for v in block.ordered}
        slot = next(s for s in range(self.capacity) if s not in used)
        self.position[node] = (block.identifier, slot)
        block.ordered.insert(rank, node)

    def schedule(self, runs, contrast, reverse_packets=False):
        """Collect each tile's disjoint update segments and give it one writer."""
        offsets = {}
        by_rank = []
        by_id = {}
        for block in self.blocks:
            offsets[block.identifier] = len(by_rank)
            by_rank.extend([block] * len(block.ordered))
            by_id[block.identifier] = block

        packets = defaultdict(list)
        for a, begin, end, factor in runs:
            left = self.position[a][0]
            while begin < end:
                block = by_rank[begin]
                first = offsets[block.identifier]
                stop = min(end, first + len(block.ordered))
                key = tuple(sorted((left, block.identifier)))
                packets[key].append((a, block.identifier, begin - first, stop - first, factor))
                begin = stop

        pairs = 0
        keys = reversed(packets) if reverse_packets else packets
        for key in keys:
            values = self.tiles[key]
            for a, block_id, lo, hi, factor in packets[key]:
                group = by_id[block_id].ordered
                for i in range(lo, hi):
                    b = group[i]
                    _, offset = self.coordinate(a, b)
                    values[offset] += factor * contrast[b]
                    pairs += 1
        return pairs, sum(map(len, packets.values())), len(packets)


def tree_geometry(children):
    """Preorder, clade sizes, topological depths, and parents for old nodes."""
    parent = {}
    order = []
    depth = {0: 0}
    stack = [0]
    while stack:
        a = stack.pop()
        order.append(a)
        for b in reversed(children.get(a, ())):
            parent[b] = a
            depth[b] = depth[a] + 1
            stack.append(b)
    size = {}
    for a in reversed(order):
        size[a] = 1 + sum(size[b] for b in children.get(a, ()))
    return order, size, depth, parent


def interval_runs(children, target):
    """Exact old-cell work of scikit-bio 0.7.3's nested BME update."""
    order, size, depth, parent = tree_geometry(children)
    rank = {a: i for i, a in enumerate(order)}
    spine = [target]
    while spine[-1] in parent:
        spine.append(parent[spine[-1]])

    cousin_level = {}
    for level, (current, ancestor) in enumerate(zip(spine, spine[1:])):
        cousin = next(b for b in children[ancestor] if b != current)
        for a in order[rank[cousin]:rank[cousin] + size[cousin]]:
            cousin_level[a] = level

    runs = []
    for a in order:
        if a not in cousin_level:
            below_target = rank[target] < rank[a] < rank[target] + size[target]
            if not below_target:
                continue
            exponent = depth[a] + 1 - depth[target]
        else:
            exponent = depth[a] + 2 * cousin_level[a] + 2 - depth[target]
        if size[a] > 1:
            runs.append((a, rank[a] + 1, rank[a] + size[a], Fraction(1, 2 ** exponent)))

    for level, a in enumerate(spine[1:]):
        factor = Fraction(1, 2 ** (level + 2))
        if rank[a] > 0:
            runs.append((a, 0, rank[a], factor))
        end = rank[a] + size[a]
        if end < len(order):
            runs.append((a, end, len(order), factor))
    return runs
