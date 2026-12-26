"""Realize a feasible marked forest by rooted subtree transfers.

An ordinary tree is an integer taxon or a pair of ordinary trees. Child order
does not matter. Supply a partition of the taxa and a fresh integer marker,
including the marker in one of the blocks. The caller guarantees feasibility.
"""


class Index:
    def __init__(self, tree):
        self.nodes, self.children, self.parent = [], [], []
        self.size = []
        todo, roots = [(tree, False)], []
        while todo:
            t, finish = todo.pop()
            if isinstance(t, tuple) and not finish:
                todo.extend([(t, True), (t[1], False), (t[0], False)])
                continue
            v = len(self.nodes)
            self.nodes.append(t)
            self.parent.append(None)
            if finish:
                r, l = roots.pop(), roots.pop()
                self.children.append((l, r))
                self.parent[l] = self.parent[r] = v
                self.size.append(self.size[l] + self.size[r])
            else:
                self.children.append(())
                self.size.append(1)
            roots.append(v)

    def counts(self, labels):
        below = []
        for i, kids in enumerate(self.children):
            if kids:
                below.append(below[kids[0]] + below[kids[1]])
            else:
                below.append(int(self.nodes[i] in labels))
        return below

    def top(self, labels):
        if not labels:
            raise ValueError("empty block")
        return self.counts(labels).index(len(labels))

    def label_set(self, v):
        # A binary subtree occupies a contiguous postorder interval.
        return frozenset(self.nodes[i] for i in range(v + 2 - 2*self.size[v], v+1)
                         if not self.children[i])

    def replace(self, v, piece):
        while self.parent[v] is not None:
            parent = self.parent[v]
            l, r = self.children[parent]
            sibling = self.nodes[r if l == v else l]
            if piece is None:
                piece = sibling
            else:
                piece = (piece, sibling)
            v = parent
        return piece

    def tops(self, partition):
        """Find the root of each disjoint span."""
        block = {x: j for j, part in enumerate(partition) for x in part}
        active = [None] * len(self.nodes)
        tops = {}
        for i, kids in enumerate(self.children):
            if kids:
                signals = [active[k] for k in kids if active[k] is not None]
                if not signals:
                    continue
                j = signals[0][0]
                if any(z != j for z, _ in signals):
                    raise ValueError("intersecting spans")
                count = sum(v for _, v in signals)
            else:
                j, count = block[self.nodes[i]], 1
            if count == len(partition[j]):
                tops[j] = i
            else:
                active[i] = j, count
        return tops


def host_labels(target, start, part):
    """The sibling of the moved block in the target restricted to both blocks."""
    counts = target.counts(part)
    v = start
    while True:
        parent = target.parent[v]
        l, r = target.children[parent]
        sibling = r if v == l else l
        if counts[sibling]:
            return target.label_set(sibling) & part
        v = parent


def transfers(first, second, partition, marker):
    """Yield (moved labels, host labels in the residual tree, resulting tree)."""
    parts = [frozenset(b) for b in partition]
    target = Index((second, marker))
    current = first
    while len(parts) > 1:
        source = Index((current, marker))
        roots = source.tops(parts)
        i = min((j for j, p in enumerate(parts) if marker not in p),
                key=lambda j: source.size[roots[j]])
        b = parts[i]
        if len(b) == source.size[-1] - 1:
            return
        if source.size[roots[i]] != len(b):
            raise ValueError("expected a pendant block")

        sites = target.tops(parts)
        by_top = {v: j for j, v in sites.items()}
        v = target.parent[sites[i]]
        while v is not None and v not in by_top:
            v = target.parent[v]
        j = by_top[v] if v is not None else next(j for j, p in enumerate(parts) if marker in p)
        c = parts[j]

        piece = source.nodes[roots[i]]
        parent = source.parent[roots[i]]
        l, r = source.children[parent]
        old_host = source.label_set(r if roots[i] == l else l)
        remainder, _ = source.replace(roots[i], None)
        rest = Index(remainder)
        if c == {marker}:
            w = len(rest.nodes) - 1
        else:
            z = host_labels(target, sites[i], c)
            w = rest.top(z)
        host = rest.label_set(w)
        if old_host != host:
            current = rest.replace(w, (piece, rest.nodes[w]))
            yield b, host, current
        parts[j] = b | c
        parts.pop(i)
