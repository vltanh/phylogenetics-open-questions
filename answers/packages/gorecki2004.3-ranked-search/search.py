"""Bounded beam search for General-DLT. Run this file on a JSON list of gene trees."""

import argparse
from fractions import Fraction
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import permutations
import json
from pathlib import Path

module_path = Path(__file__).resolve().parents[1] / "gorecki2004.4-leaf-occurrences" / "occurrences.py"
spec = spec_from_file_location("dlt_occurrences", module_path)
dlt = module_from_spec(spec)
spec.loader.exec_module(dlt)


def join(a, b):
    return tuple(sorted((a, b), key=repr))


def tree(data):
    if isinstance(data, str):
        return data
    if not isinstance(data, (list, tuple)) or len(data) != 2:
        raise ValueError("expected a taxon string or a pair of subtrees")
    return join(tree(data[0]), tree(data[1]))


def labels(t):
    return {t} if isinstance(t, str) else labels(t[0]) | labels(t[1])


def neighbors(t):
    if isinstance(t, str):
        return
    for v, w in (t, t[::-1]):
        if isinstance(v, tuple):
            for a, b in (v, v[::-1]):
                yield join(a, join(b, w))
        for other in neighbors(v):
            yield join(other, w)


class RankedTree:
    def __init__(self, t):
        self.children = {}
        self.names = {}
        self.rank = {}
        self.slots = len(labels(t)) - 1

        def add(subtree):
            index = len(self.children)
            self.children[index] = ()
            if isinstance(subtree, str):
                self.names[index] = subtree
            else:
                self.rank[index] = len(self.rank)
                self.children[index] = tuple(add(x) for x in subtree)
            return index

        add(t)
        self.choices = []
        for slot in range(self.slots):
            crossing = [v for u, children in self.children.items() for v in children
                        if self.rank[u] <= slot < self.rank.get(v, self.slots)]
            self.choices.extend((slot, a, b) for a, b in permutations(crossing, 2))

    def host(self, transfers, wanted):
        """Restrict the vertical subtree before suppressing unary nodes (2004, §3.4.1)."""
        children = dict(self.children)
        parent = {v: u for u, ch in children.items() for v in ch}
        jumps = {}
        for _, source, target in sorted(transfers):
            donor, recipient = len(children), len(children) + 1
            for endpoint, below in ((donor, source), (recipient, target)):
                u = parent[below]
                children[u] = tuple(endpoint if v == below else v for v in children[u])
                children[endpoint] = (below,)
                parent[endpoint], parent[below] = u, endpoint
            jumps[donor] = recipient

        @cache
        def marked(v):
            if v in self.names:
                return self.names[v] in wanted
            return any(marked(c) for c in children[v])

        root = 0
        while root not in self.names:
            kept = [v for v in children[root] if marked(v)]
            if len(kept) != 1:
                break
            root = kept[0]
        keep = set()

        def collect(v):
            keep.add(v)
            for c in children[v]:
                if marked(c):
                    collect(c)

        collect(root)
        graph = {}

        @cache
        def normalize(v):
            if v in self.names:
                graph[v] = self.names[v]
            else:
                cs = [normalize(c) for c in children[v] if c in keep]
                if v in jumps and jumps[v] in keep:
                    graph[v] = ("donor", cs[0], normalize(jumps[v]))
                elif len(cs) == 1:
                    return cs[0]
                else:
                    graph[v] = ("speciation", *cs)
            return v

        normalized_root = normalize(root)
        return graph, normalized_root


def search(genes, transfers=2, width=2, rounds=2, costs=(1, 1, 1), loss_rule="2018"):
    """Return a backbone, transfer slots and exact summed score of the returned graph."""
    if isinstance(genes, (str, bytes)):
        raise ValueError("expected a collection of gene trees")
    genes = [tree(g) for g in genes]
    if not genes or min(transfers, rounds) < 0 or width < 1:
        raise ValueError("expected gene trees, nonnegative budgets and positive beam width")
    costs = tuple(Fraction(cost) for cost in costs)
    if len(costs) != 3 or min(costs) < 0 or loss_rule not in ("2004", "2018"):
        raise ValueError("expected three nonnegative event costs and a supported loss convention")
    sets = [frozenset(labels(g)) for g in genes]
    taxa = sorted(set.union(*(set(s) for s in sets)))
    start = taxa[0]
    for taxon in taxa[1:]:
        start = join(start, taxon)

    @cache
    def decorate(t):
        backbone = RankedTree(t)

        def evaluate(candidate):
            families = {s: backbone.host(candidate, s) for s in set(sets)}
            return sum(dlt.score(g, *families[s], costs, loss_rule=loss_rule) for g, s in zip(genes, sets))

        beam = [()]
        best = (evaluate(()), ())
        for _ in range(min(transfers, backbone.slots)):
            proposals = set()
            for c in beam:
                used = {slot for slot, *_ in c}
                proposals.update(tuple(sorted((*c, move))) for move in backbone.choices
                                 if move[0] not in used)
            if not proposals:
                break
            ranked = sorted((evaluate(c), c) for c in proposals)
            if ranked[0][0] < best[0]:
                best = ranked[0]
            beam = [c for _, c in ranked[:width]]
        return best

    current = start
    for _ in range(rounds):
        options = sorted(set(neighbors(current)), key=repr)
        if not options:
            break
        new = min(options, key=lambda t: decorate(t)[0])
        if decorate(new)[0] >= decorate(current)[0]:
            break
        current = new
    value, decoration = decorate(current)
    host = RankedTree(current)
    return {"score": value, "tree": current, "transfers": decoration,
            "vertical_children": host.children, "species_labels": host.names,
            "speciation_ranks": host.rank}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON file containing a nonempty list of rooted binary gene trees")
    parser.add_argument("--transfers", type=int, default=2)
    parser.add_argument("--width", type=int, default=2)
    parser.add_argument("--rounds", type=int, default=2)
    parser.add_argument("--costs", type=Fraction, nargs=3, default=(1, 1, 1))
    parser.add_argument("--loss-rule", choices=("2004", "2018"), default="2018")
    args = parser.parse_args()
    result = search(json.loads(Path(args.input).read_text()), args.transfers,
                    args.width, args.rounds, args.costs, args.loss_rule)
    value = result["score"]
    result["score"] = int(value) if value.denominator == 1 else str(value)
    print(json.dumps(result))
