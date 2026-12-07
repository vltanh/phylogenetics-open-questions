"""Exact quartet optima and single-four-set sensitivity. Taxa are 0,...,n-1."""
from dataclasses import dataclass


@dataclass(frozen=True)
class Best:
    score: int
    count: int


def merge(old, new):
    if old is None or old.score < new.score:
        return new
    if old.score == new.score:
        return Best(old.score, old.count + new.count)
    return old


def resolutions(four):
    a, b, c, d = four
    return [(a, b, c, d), (a, c, b, d), (a, d, b, c)]


def marked(q, left, right):
    def side(x):
        bit = 1 << x
        if bit & left:
            return 0
        if bit & right:
            return 1
        return 2
    a, b, c, d = map(side, q)
    return ((a == b and len({a, c, d}) == 3)
            or (c == d and len({a, b, c}) == 3))


class QuartetTable:
    """The outgroup is taxon n-1. Input is a mapping ab|cd -> integer weight."""

    def __init__(self, n, weights):
        if n < 4:
            raise ValueError("at least four taxa are needed")
        for q, weight in weights.items():
            if len(q) != 4 or len(set(q)) != 4 or not all(0 <= x < n for x in q):
                raise ValueError("a quartet needs four distinct in-range taxa")
            if not isinstance(weight, int):
                raise TypeError("an integer weight is required")
        self.n = n
        self.root = (1 << (n - 1)) - 1
        self.inside = {}
        self.edges = {}
        self.ties = {}
        for parent in range(1, self.root + 1):
            if parent.bit_count() == 1:
                self.inside[parent] = Best(0, 1)
                continue
            edges = []
            optimum = None
            left = (parent - 1) & parent
            while left:
                right = parent ^ left
                if left & (parent & -parent):
                    toll = sum(w for q, w in weights.items() if marked(q, left, right))
                    edges.append((left, right, toll))
                    lval, rval = self.inside[left], self.inside[right]
                    optimum = merge(optimum, Best(lval.score + rval.score + toll,
                                                  lval.count * rval.count))
                left = (left - 1) & parent
            self.inside[parent] = optimum
            self.edges[parent] = edges
            self.ties[parent] = [(a, b) for a, b, t in edges
                                 if self.inside[a].score + self.inside[b].score + t == optimum.score]

        outside = {self.root: Best(0, 1)}
        self.forced = []
        for parent in range(self.root, 0, -1):
            for a, b, toll in self.edges.get(parent, ()):
                context = outside[parent]
                u, v = self.inside[a], self.inside[b]
                self.forced.append((a, b, Best(context.score + u.score + v.score + toll,
                                               context.count * u.count * v.count)))
                for child, sibling in ((a, v), (b, u)):
                    extension = Best(context.score + sibling.score + toll,
                                     context.count * sibling.count)
                    outside[child] = merge(outside.get(child), extension)

    def optima(self, clade=None):
        """Yield every optimal canonical binary tree after deleting its outgroup."""
        if clade is None:
            clade = self.root
        if clade.bit_count() == 1:
            yield clade.bit_length() - 1
            return
        for a, b in self.ties[clade]:
            for u in self.optima(a):
                for v in self.optima(b):
                    yield (u, v)

    def conditional(self, four):
        """Return the three best ordinary scores and their multiplicities."""
        four = tuple(four)
        if len(four) != 4 or len(set(four)) != 4 or not all(0 <= x < self.n for x in four):
            raise ValueError("four distinct in-range taxa required")
        answer = {}
        for q in resolutions(four):
            best = None
            for a, b, candidate in self.forced:
                if marked(q, a, b):
                    best = merge(best, candidate)
            assert best.score % 2 == 0 and best.count % 2 == 0
            answer[q] = Best(best.score // 2, best.count // 2)
        return answer


def _resolution_key(q):
    a, b, c, d = q
    left, right = sorted((tuple(sorted((a, b))), tuple(sorted((c, d)))))
    return left + right


def reweight(profile, changes):
    """Apply signed changes on the queried four-set, regardless of pair ordering."""
    keys = {_resolution_key(q) for q in profile}
    deltas = {}
    for quartet, change in changes.items():
        key = _resolution_key(quartet)
        if key not in keys:
            raise ValueError("every change must refer to a resolution in the queried profile")
        if not isinstance(change, int):
            raise TypeError("an integer weight change is required")
        deltas[key] = deltas.get(key, 0) + change

    best = None
    for q, result in profile.items():
        best = merge(best, Best(result.score + deltas.get(_resolution_key(q), 0), result.count))
    return best
