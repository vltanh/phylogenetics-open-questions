"""Binary query and network records for the prescribed-forest search."""

from dataclasses import dataclass

from graphs import Rejected, maps, profile, require
from hulls import with_forest


def nat(n):
    require(n >= 0, "negative integer")
    word = format(n, "b")
    return "1" * len(word) + "0" + word


def vertex(v):
    tag, n = v
    require(tag in (0, 1), "invalid tag")
    return str(tag) + nat(n)


def records(items, encode):
    return nat(len(items)) + "".join(map(encode, items))


def pair(a, b):
    return b * b + a if a < b else a * a + a + b


def key(v):
    return 2 * v[1] + v[0]


def list_code_key(word):
    """Sort in Encodable (List Bool) order without squaring unbounded keys."""
    if word in ("", "0"):
        return 0, len(word), ""
    if word[-1] == "1":
        initial, base = word[:-1], 3
    else:
        initial, base = word[:-2], 2 + 2 * int(word[-2])
    return len(initial), base, initial[::-1]


def sorted_records(items, encode):
    encoded = sorted(map(encode, items), key=list_code_key)
    return nat(len(encoded)) + "".join(encoded)


def taxon_name(x):
    return "x" + format(x, "b")


def numbers(xs):
    return records(sorted(xs), nat)


def vertices(xs):
    return records(sorted(xs, key=key), vertex)


class Reader:
    def __init__(self, bits):
        require(not set(bits) - {"0", "1"}, "expected binary input")
        self.bits = bits
        self.index = 0

    def take(self, size):
        self.index += size
        require(self.index <= len(self.bits), "truncated record")
        return self.bits[self.index - size:self.index]

    def nat(self):
        length = 0
        while self.take(1) == "1":
            length += 1
        require(length > 0, "missing digits")
        digits = self.take(length)
        require(length == 1 or digits[0] == "1", "leading zero")
        return int(digits, 2)

    def vertex(self):
        return int(self.take(1)), self.nat()

    def records(self, read):
        n = self.nat()
        require(n <= len(self.bits) - self.index, "impossible record count")
        return tuple(read() for _ in range(n))

    def end(self):
        require(self.index == len(self.bits), "trailing data")


def materialize(plant, taxa, row):
    n = len(taxa)
    require(n >= 2 and len(row) == n - 2, "invalid row size")
    require(all(1 < len(c) and c < taxa for c in row), "invalid clade")
    require(all(not a & b or a <= b or b <= a for a in row for b in row), "overlap")
    clusters = {taxa} | row | {frozenset({x}) for x in taxa}
    nodes = {c: taxon_name(next(iter(c))) if len(c) == 1 else f"fork{i}"
             for i, c in enumerate(sorted(clusters, key=sorted))}
    edges = {(plant, nodes[taxa])}
    for c in clusters - {taxa}:
        parent = min((a for a in clusters if c < a), key=len)
        edges.add((nodes[parent], nodes[c]))
    tree = frozenset(edges)
    expected = frozenset(frozenset(map(taxon_name, c)) for c in row)
    require(profile(plant, tree, frozenset(map(taxon_name, taxa)), binary=True) == expected,
            "row reconstruction")
    return tree


@dataclass(frozen=True)
class Query:
    k: int
    s: int
    w: int
    taxa: frozenset
    rows: tuple
    forest: frozenset

    def encode(self):
        return (nat(self.k) + nat(self.s) + nat(self.w) + numbers(self.taxa)
                + records(self.rows, lambda row: sorted_records(row, numbers))
                + sorted_records(self.forest, vertices))

    @classmethod
    def decode(cls, bits):
        r = Reader(bits)
        nums = lambda: frozenset(r.records(r.nat))
        rows = lambda: frozenset(r.records(nums))
        block = lambda: frozenset(r.records(r.vertex))
        q = cls(r.nat(), r.nat(), r.nat(), nums(), r.records(rows), frozenset(r.records(block)))
        r.end()
        require(q.encode() == bits, "noncanonical query")
        return q

    def inputs(self):
        require(len(self.rows) == 4, "invalid row count")
        plant = "plant"
        labels = frozenset(map(taxon_name, self.taxa))
        trees = tuple(materialize(plant, self.taxa, row) for row in self.rows)

        def name(v):
            if v == (1, 0):
                return plant
            require(v[0] == 0, "internal label in forest")
            return taxon_name(v[1])
        forest = tuple(frozenset(map(name, b)) for b in self.forest)
        return plant, labels, trees, forest


def graph_record(root, nodes, arcs):
    edges = sorted(arcs, key=lambda e: pair(key(e[0]), key(e[1])))
    return vertex(root) + vertices(nodes) + records(edges, lambda e: vertex(e[0]) + vertex(e[1]))


def read_network(word):
    r = Reader(word)
    root = r.vertex()
    nodes = frozenset(r.records(r.vertex))
    arcs = frozenset(r.records(lambda: (r.vertex(), r.vertex())))
    r.end()
    require(word == graph_record(root, nodes, arcs), "noncanonical network")
    return root, nodes, arcs


def encode_network(network, taxa):
    vertices = set(maps(network.root, network.edges)[0])
    labels = {taxon_name(x): (0, x) for x in taxa}
    require(labels.keys() == network.taxa, "output labels")
    labels.update({v: (1, i) for i, v in enumerate(sorted(vertices - network.taxa))})
    arcs = {(labels[u], labels[v]) for u, v in network.edges}
    return graph_record(labels[network.root], set(labels.values()), arcs)


def solve(bits, *, full):
    """Read a binary query and return the acceptance bit and binary output word."""
    try:
        q = Query.decode(bits)
        network = with_forest(*q.inputs(), q.k, q.s, q.w if full else None)
        if network is not None:
            return True, encode_network(network, q.taxa)
    except Rejected:
        pass
    return False, ""
