"""Agreement forests for collections of binary trees or forests."""
from dataclasses import dataclass


@dataclass(frozen=True)
class Tree:
    labels: frozenset
    sides: frozenset
    rooted: bool

    def restrict(self, group):
        labels = group | {None} if self.rooted else group
        return Tree(labels, frozenset(s for e in self.sides
                                      if (s := e & labels) and s != labels), self.rooted)

    def arms(self, cherry):
        parts = [e for e in self.sides if e.isdisjoint(cherry)]
        return [s for s in parts if not any(s < t for t in parts)]


def parse(expr, rooted):
    """Binary brackets with integer leaves. A planted root leaf can head a top pair."""
    parts = set()

    def rec(t):
        if type(t) is int:
            s = frozenset({t})
        else:
            a, b = map(rec, t)
            if not a.isdisjoint(b):
                raise ValueError("repeated label")
            s = a | b
        parts.add(s)
        return s

    labels = rec(expr)
    if rooted:
        labels |= {None}
    else:
        parts.discard(labels)
    return Tree(labels, frozenset(parts | {labels - s for s in parts}), rooted)


def meet(partitions):
    groups, *rest = partitions
    for row in rest:
        groups = [x & y for x in groups for y in row if not x.isdisjoint(y)]
    return groups


def owner(forest, group):
    return next(t for t in forest if group <= t.labels)


def overlap(forests, groups):
    for forest in forests:
        for tree in forest:
            inside = [g for g in groups if g <= tree.labels]
            for edge in tree.sides:
                conflict = [g for g in inside if g & edge and g - edge]
                if len(conflict) > 1:
                    return edge, conflict[:2]
    return None


def branches(trees, group, cherry):
    cells = meet([tree.arms(cherry) for tree in trees])
    a, b = sorted(cherry)
    # With at most two arms per tree, deletion of either leaf gives the same restrictions.
    yield [frozenset({a}), group - {a}]
    if len(cells) > 2:
        yield [frozenset({b}), group - {b}]
    for retained in cells:
        if trees[0].rooted and None not in retained:
            continue
        yield [cherry | (retained - {None})] + [s for s in cells if s != retained]


def search(forests, groups, limit):
    if len(groups) > limit:
        return None

    def least(candidates):
        return min((p for p in candidates if p is not None), key=len, default=None)

    clash = overlap(forests, groups)
    if clash:
        edge, pair = clash
        return least(search(forests, [h for h in groups if h != g] +
                            [g & edge, g - edge], limit) for g in pair)

    blocks = [[owner(f, g).restrict(g) for f in forests] for g in groups]
    # These spans are disjoint. All further restrictions can use the block trees.
    components = list(zip(*blocks))
    for i, trees in enumerate(blocks):
        if all(t == trees[0] for t in trees):
            continue
        group = groups[i]
        rest = groups[:i] + groups[i+1:]
        cherry = min((s for s in trees[0].sides if len(s) == 2 and None not in s),
                     key=lambda s: sorted(s))
        if all(cherry in t.sides for t in trees):
            a, b = sorted(cherry)
            smaller = [group - {b}] + rest
            sol = search(components, smaller, limit)
            if sol is None:
                return None
            return [g | {b} if a in g else g for g in sol]
        return least(search(components, rest + parts, limit)
                     for parts in branches(trees, group, cherry) if len(rest) + len(parts) <= limit)
    return groups


def minimum(collection, limit, rooted=False):
    """Return a minimum partition of order at most limit, or None if infeasible."""
    forests = [[parse(t, rooted) for t in forest] for forest in collection]
    if not forests or any(not f for f in forests):
        raise ValueError("empty input")
    partitions = [[t.labels - {None} for t in f] for f in forests]
    leaves = frozenset.union(*partitions[0])
    for row in partitions:
        if frozenset.union(*row) != leaves or sum(map(len, row)) != len(leaves):
            raise ValueError("label sets disagree or components overlap")
    return search(forests, meet(partitions), limit)
