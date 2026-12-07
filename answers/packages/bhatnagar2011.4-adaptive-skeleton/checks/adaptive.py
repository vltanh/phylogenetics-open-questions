"""Exact rational adaptive posterior surveys and scalar optimization."""

from bisect import bisect_left, bisect_right
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import comb, prod


def probability_law(law, convert):
    canonical = defaultdict(F)
    for atom, weight in law.items():
        weight = F(weight)
        if weight < 0:
            raise ValueError("probability weights must be nonnegative")
        if weight:
            canonical[convert(atom)] += weight
    if sum(canonical.values()) != 1:
        raise ValueError("probability weights must sum to one")
    return dict(canonical)


def simplex_law(law):
    canonical = probability_law(law, lambda point: tuple(map(F, point)))
    dimension = len(next(iter(canonical)))
    if not dimension or any(
        len(point) != dimension or min(point) < 0 or sum(point) != 1 for point in canonical
    ):
        raise ValueError("posterior atoms must share a nonempty probability simplex")
    return canonical


def positive_integer(value, label):
    if type(value) is not int or value < 1:
        raise ValueError(f"{label} must be a positive integer")


def nonnegative_integer(value, label):
    if type(value) is not int or value < 0:
        raise ValueError(f"{label} must be a nonnegative integer")


def square(point):
    return sum(x*x for x in point)


@dataclass
class Cell:
    atoms: dict
    low: tuple
    radius: F
    active: tuple
    vertices: tuple
    gap: F
    children: list


def make_cell(law, max_depth, objective=square, depth=0, split='dyadic'):
    q = len(next(iter(law)))
    low = tuple(min(p[j] for p in law) for j in range(q))
    r = 1-sum(low)
    active = tuple(j for j in range(q) if any(p[j] > low[j] for p in law))
    vertices = tuple(
        tuple(x+r*(j == k) for k, x in enumerate(low)) for j in active
    ) if r else (low,)
    gap = F(0)
    if r:
        for p, weight in law.items():
            envelope = sum((p[j]-low[j])*objective(v)/r for j, v in zip(active, vertices))
            gap += weight*(envelope-objective(p))
    assert gap >= 0
    children = []
    if len(law) > 1 and depth < max_depth:
        bins = defaultdict(dict)
        if split == "dyadic":
            scale = 2 ** (depth+1)
            for point, weight in law.items():
                key = tuple(min(scale-1, (x*scale).__floor__()) for x in point)
                bins[key][point] = weight
        elif split == "span":
            axis = max(range(q), key=lambda j: max(p[j] for p in law)-low[j])
            distinct = sorted(set(p[axis] for p in law))
            cut = distinct[len(distinct)//2]
            for point, weight in law.items():
                bins[point[axis] >= cut][point] = weight
        else:
            raise ValueError("unknown split rule")
        children = [
            make_cell(bucket, max_depth, objective, depth+1, split)
            for bucket in bins.values()
        ]
    return Cell(law, low, r, active, vertices, gap, children)


@dataclass
class Plan:
    gap: F
    cell: Cell = None
    left: object = None
    right: object = None


def table(cell, budget):
    out = {}
    if len(cell.vertices) <= budget:
        out[len(cell.vertices)] = Plan(cell.gap, cell=cell)
    if cell.children:
        joined = {0: Plan(F(0))}
        for child in cell.children:
            nxt = {}
            child_options = table(child, budget)
            for used, first in joined.items():
                for extra, second in child_options.items():
                    if used+extra > budget:
                        continue
                    value = first.gap+second.gap
                    if used+extra not in nxt or value < nxt[used+extra].gap:
                        nxt[used+extra] = Plan(value, left=first, right=second)
            joined = nxt
        for count, plan in joined.items():
            if count not in out or plan.gap < out[count].gap:
                out[count] = plan
    return out


def leaves(plan):
    if plan.cell is not None:
        yield plan.cell
    elif plan.left is not None:
        yield from leaves(plan.left)
        yield from leaves(plan.right)


class NoFeasiblePruning(ValueError):
    pass


def adaptive_survey(law, budget, depth, objective=square, split="dyadic"):
    positive_integer(budget, "budget")
    nonnegative_integer(depth, "depth")
    if split not in ("dyadic", "span"):
        raise ValueError("unknown split rule")
    return _adaptive_survey(simplex_law(law), budget, depth, objective, split)


def _adaptive_survey(law, budget, depth, objective, split):
    root = make_cell(law, depth, objective, split=split)
    costs = table(root, budget)
    if not costs:
        raise NoFeasiblePruning("no tree partition fits the available vertex slots")
    slots, plan = min(costs.items(), key=lambda x: (x[1].gap, x[0]))
    result = defaultdict(F)
    for leaf in leaves(plan):
        if not leaf.radius:
            result[leaf.low] += sum(leaf.atoms.values())
        else:
            for j, vertex in zip(leaf.active, leaf.vertices):
                result[vertex] += sum(
                    w*(p[j]-leaf.low[j])/leaf.radius for p, w in leaf.atoms.items()
                )
    assert len(result) <= slots
    assert sum(result.values()) == sum(law.values())
    q = len(next(iter(law)))
    assert all(
        sum(w*p[j] for p, w in result.items()) == sum(w*p[j] for p, w in law.items())
        for j in range(q)
    )
    assert sum(w*objective(p) for p, w in result.items()) == (
        sum(w*objective(p) for p, w in law.items()) + plan.gap
    )
    return dict(result), plan.gap


def binary_knots(law, knots, budget, objective):
    """Minimum chord slack over at most budget knots, using Monge DP."""
    positive_integer(budget, "budget")
    law = probability_law(law, F)
    if min(law) < 0 or max(law) > 1:
        raise ValueError("binary posterior coordinates must lie in [0, 1]")
    candidates = sorted(set(map(F, knots)) | set(law))
    xmin, xmax = min(law), max(law)
    if xmin == xmax:
        return [xmin], F(0)
    candidates = [x for x in candidates if xmin <= x <= xmax]
    if budget < 2:
        raise ValueError("a nonconstant law needs at least two knots")
    coords = sorted(law)
    q = len(candidates)
    pref = [(F(0), F(0), F(0))]
    for x in coords:
        w, wx, wf = pref[-1]
        pref.append((w+law[x], wx+law[x]*x, wf+law[x]*objective(x)))
    left = [bisect_right(coords, x) for x in candidates]
    right = [bisect_left(coords, x) for x in candidates]
    values = [objective(x) for x in candidates]

    def interval(i, j):
        a, b = candidates[i], candidates[j]
        lo, hi = pref[left[i]], pref[right[j]]
        w, wx, wf = (jv-iv for iv, jv in zip(lo, hi))
        slope = (values[j]-values[i])/(b-a)
        return w*(values[i]-a*slope) + slope*wx - wf

    previous = [None]*q
    previous[0] = F(0)
    choices = [[None]*q]
    for level in range(2, min(q, budget)+1):
        current = [None]*q
        parents = [None]*q

        def fill(first, last, i0, i1):
            if first > last:
                return
            j = (first+last)//2
            candidates_i = range(i0, min(i1, j-1)+1)
            current[j], i_best = min(
                (previous[i]+interval(i, j), i) for i in candidates_i if previous[i] is not None
            )
            parents[j] = i_best
            fill(first, j-1, i0, i_best)
            fill(j+1, last, i_best, i1)

        fill(level-1, q-1, level-2, q-2)
        previous = current
        choices.append(parents)

    indices = [q-1]
    for parents in reversed(choices[1:]):
        indices.append(parents[indices[-1]])
    return [candidates[i] for i in reversed(indices)], previous[-1]


def simplex_grid(law, denominator):
    positive_integer(denominator, "denominator")
    return _simplex_grid(simplex_law(law), denominator)


def _simplex_grid(law, denominator):
    out = defaultdict(F)
    for point, weight in law.items():
        floors = tuple((denominator*x).__floor__() for x in point)
        cumul = [F(0)]
        for x, a in zip(point, floors):
            cumul.append(cumul[-1] + denominator*x-a)
        cuts = {F(0), F(1)}
        for x in cumul:
            cuts.add(1 - (x-x.__floor__()))
        cuts = sorted(cuts)
        for left, right in zip(cuts, cuts[1:]):
            u = (left+right)/2
            shifts = tuple((b+u).__floor__()-(a+u).__floor__() for a, b in zip(cumul, cumul[1:]))
            vertex = tuple(F(a+b, denominator) for a, b in zip(floors, shifts))
            out[vertex] += weight*(right-left)
    return dict(out)


def best_survey(law, budget, depth, objective=square, *, grid_denominator=None):
    """Compare both adaptive trees with the selected feasible full simplex lattice."""
    positive_integer(budget, "budget")
    nonnegative_integer(depth, "depth")
    law = simplex_law(law)
    q = len(next(iter(law)))
    if grid_denominator is not None:
        positive_integer(grid_denominator, "grid denominator")
        if comb(grid_denominator+q-1, q-1) > budget:
            raise ValueError("the specified full grid exceeds the budget")
    if q == 1:
        return law, F(0), "singleton"

    alternatives = []
    for method in ("dyadic", "span"):
        try:
            atoms, slack = _adaptive_survey(law, budget, depth, objective, method)
        except NoFeasiblePruning:
            continue
        alternatives.append((atoms, slack, method))
    if q <= budget:
        mesh = grid_denominator
        if mesh is None:
            mesh = 1
            while comb(mesh+q, q-1) <= budget:
                mesh += 1
        atoms = _simplex_grid(law, mesh)
        slack = sum(w*objective(p) for p, w in atoms.items())-sum(
            w*objective(p) for p, w in law.items()
        )
        alternatives.append((atoms, slack, "grid"))
    if not alternatives:
        raise ValueError("no supported survey fits the budget")
    return min(alternatives, key=lambda option: (option[1], len(option[0])))


def global_grid_gap(law, mesh):
    """Best quadratic slack using the full simplex lattice of denominator mesh."""
    positive_integer(mesh, "grid denominator")
    gap = F(0)
    for p, w in simplex_law(law).items():
        for x in p:
            a = F((mesh*x).__floor__(), mesh)
            gap += w*(x-a)*(a+F(1, mesh)-x)
    return gap


def potts_update(law, eigenvalue, degree):
    nonnegative_integer(degree, "degree")
    law = simplex_law(law)
    eigenvalue = F(eigenvalue)
    q = len(next(iter(law)))
    if q > 1 and not -F(1, q-1) <= eigenvalue <= 1:
        raise ValueError("eigenvalue gives a negative transition probability")
    if any(sum(w*p[j] for p, w in law.items()) != F(1, q) for j in range(q)):
        raise ValueError("posterior law must have a uniform prior")
    child_mass = defaultdict(F)
    for atoms in product(law, repeat=degree):
        z = tuple(prod(1-eigenvalue+q*eigenvalue*p[j] for p in atoms) for j in range(q))
        total = F(sum(z))
        mass = total/q
        if mass:
            child_mass[tuple(x/total for x in z)] += mass*prod(law[p] for p in atoms)
    assert sum(child_mass.values()) == 1
    return dict(child_mass)
