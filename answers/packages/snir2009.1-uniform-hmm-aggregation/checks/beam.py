"""Sparse NET-HMM likelihood, path and optimization certificates in rational arithmetic.

State names are integers in range(model.size). The model supplies the masses
of selected initial states, normalized sparse transition rows and sitewise
emission bounds valid for all states. These oracle contracts include entries
never visited by the algorithm. Transition zero is the identity.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from typing import Protocol


class Model(Protocol):
    size: int
    length: int

    def seed(self, width: int) -> dict[int, F]: ...
    def row(self, site: int, x: int) -> dict[int, F]: ...
    def emit(self, site: int, x: int) -> F: ...
    def bounds(self, site: int) -> tuple[F, F]: ...


@dataclass
class Beam:
    lower: F
    upper: F
    kept: F
    path: tuple[int, ...]
    path_mass: F
    counts: dict[tuple[int, int], F] | None
    edges: int
    emissions: int

    @property
    def posterior_error(self):
        return None if not self.kept else (self.upper - self.kept) / self.upper

    @property
    def global_path(self):
        return self.path_mass >= self.upper - self.kept


def probability(value):
    if type(value) not in (F, int) or not 0 <= value <= 1:
        raise ValueError("Expected an exact probability.")
    return F(value)


def vector(values, n):
    if not values or any(type(x) is not int or x not in range(n) for x in values):
        raise ValueError("Invalid state vector.")
    return {x: probability(p) for x, p in values.items()}


def scan(model: Model, width: int) -> Beam:
    """Retain the most massive prefixes at every later cut, breaking ties by state."""
    if width < 1 or model.size < 1 or model.length < 1:
        raise ValueError("Expected positive width, state count and alignment length.")
    p = vector(model.seed(width), model.size)
    if len(p) > width or sum(p.values()) > 1 or (width >= model.size and sum(p.values()) != 1):
        raise ValueError("Invalid initial mass.")
    bounds = [tuple(map(probability, model.bounds(i))) for i in range(model.length)]
    low = [F(1)] * (model.length + 1)
    high = [F(1)] * (model.length + 1)
    for i in reversed(range(model.length)):
        lo, hi = bounds[i]
        if lo > hi:
            raise ValueError("Reversed emission bounds.")
        low[i] = lo * low[i + 1]
        high[i] = hi * high[i + 1]
    layers = []
    parents = []
    lower = upper = F(0)
    previous_total = F(1)
    best = p
    emissions = edges = 0
    for i in range(model.length):
        if i:
            p = {x: p[x] for x in sorted(p, key=lambda x: (-p[x], x))[:width]}
        dropped = previous_total - sum(p.values())
        lower += dropped * low[i]
        upper += dropped * high[i]
        links = {}
        nxt = {}
        back = {}
        peak = {}
        cache = {}
        lo, hi = bounds[i]
        for x, mass in p.items():
            row = vector(model.row(i, x), model.size) if i else {x: F(1)}
            if sum(row.values()) != 1:
                raise ValueError("A transition row must have total mass one.")
            for y, weight in row.items():
                if not weight:
                    continue
                if y not in cache:
                    cache[y] = probability(model.emit(i, y))
                    if not lo <= cache[y] <= hi:
                        raise ValueError("Observed emission outside its envelope.")
                k = weight * cache[y]
                links[x, y] = k
                nxt[y] = nxt.get(y, 0) + mass * k
                if y not in peak or best[x] * k > peak[y]:
                    peak[y] = best[x] * k
                    back[y] = x
        layers.append((p, links))
        parents.append(back)
        edges += len(links)
        emissions += len(cache)
        p, best = nxt, peak
        previous_total = sum(p.values())
    last = max(best, key=best.get)
    path = [last]
    for back in reversed(parents[1:]):
        path.append(back[path[-1]])
    kept = previous_total
    counts = None
    if kept:
        counts = {}
        beta = dict.fromkeys(p, F(1))
        for active, links in reversed(layers[1:]):
            prev = dict.fromkeys(active, F(0))
            for (x, y), k in links.items():
                step = k * beta.get(y, 0)
                prev[x] += step
                if step:
                    counts[x, y] = counts.get((x, y), 0) + active[x] * step / kept
            beta = prev
    return Beam(
        kept + lower, kept + upper, kept, tuple(reversed(path)), best[last], counts, edges, emissions
    )


@dataclass
class Choice:
    name: str
    gap: F
    scores: dict[str, Beam]
    widths: dict[str, int]
    emissions: int

    @property
    def certified(self):
        return self.gap == 0


def optimize(menu: dict[str, Model], width: int, limit: int | None = None) -> Choice:
    """Screen a menu of fitted models. Double unresolved widths up to the limit."""
    if not menu or width < 1 or (limit is not None and limit < width):
        raise ValueError("Invalid optimization menu or width.")
    scores = {}
    sizes = {}
    work = 0
    pending = list(menu)
    while pending:
        for name in pending:
            model = menu[name]
            sizes[name] = min(model.size, width)
            scores[name] = scan(model, sizes[name])
            work += scores[name].emissions
        winner = max(scores, key=lambda key: scores[key].lower)
        best = scores[winner].lower
        gap = max([F(0)] + [s.upper - best for k, s in scores.items() if k != winner])
        if not gap or width == limit:
            return Choice(winner, gap, scores, sizes, work)
        pending = [k for k, s in scores.items() if s.upper >= best and sizes[k] < menu[k].size]
        width = 2 * width if limit is None else min(2 * width, limit)
    raise ArithmeticError("Exact scores failed to resolve the menu.")
