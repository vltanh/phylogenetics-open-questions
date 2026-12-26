"""Exact rational checks for local face discovery and composed profile merges."""
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from random import Random


@dataclass(frozen=True)
class Form:
    constant: int
    slope: tuple

    def at(self, point):
        return self.constant + sum(a*b for a, b in zip(self.slope, point))

    def __sub__(self, other):
        return Form(self.constant - other.constant, tuple(a-b for a, b in zip(self.slope, other.slope)))

    def __add__(self, other):
        return Form(self.constant + other.constant, tuple(a+b for a, b in zip(self.slope, other.slope)))


@dataclass(frozen=True)
class Constraint:
    form: Form
    strict: bool = False

    def accepts(self, point):
        value = self.form.at(point)
        return value > 0 if self.strict else value >= 0


def box(dim):
    return tuple(
        Constraint(Form(1, tuple(sign if j == i else 0 for j in range(dim))))
        for i in range(dim) for sign in [-1, 1]
    )


def linear_solution(equalities, dim):
    a = [[*map(Fraction, form.slope), -Fraction(form.constant)] for form in equalities]
    for i in range(dim):
        pivot = next((j for j in range(i, dim) if a[j][i]), None)
        if pivot is None:
            return None
        a[i], a[pivot] = a[pivot], a[i]
        value = a[i][i]
        a[i] = [c/value for c in a[i]]
        for j in range(dim):
            if j != i and a[j][i]:
                factor = a[j][i]
                a[j] = [x-factor*y for x, y in zip(a[j], a[i])]
    return tuple(row[-1] for row in a)


def vertices(inequalities, dim):
    result = set()
    for equations in combinations(inequalities, dim):
        point = linear_solution(equations, dim)
        if point is not None and all(f.at(point) >= 0 for f in inequalities):
            result.add(point)
    return sorted(result)


def average(points):
    return tuple(sum(column)/len(points) for column in zip(*points))


def face_samples(forms, points, dim):
    for count in range(dim + 1):
        for equations in combinations(forms, count):
            face = [point for point in points if all(f.at(point) == 0 for f in equations)]
            if face:
                yield average(face)


def candidate_oracle(scores):
    return lambda point: max(range(len(scores)), key=lambda i: (scores[i].at(point), -i))


def discover(cell, score, oracle, dim, initial=None):
    """Return each oracle winner with its exact mixed strict/weak cell."""
    relaxed = tuple(row.form for row in cell)
    permitted = lambda point: all(row.accepts(point) for row in cell)
    point = average(vertices(relaxed, dim))
    assert permitted(point)
    known = {oracle(point)} if initial is None else set(initial)
    while True:
        previous = set(known)
        for q in sorted(previous):
            forms = relaxed + tuple(score(q)-score(p) for p in sorted(previous) if p != q)
            points = vertices(forms, dim)
            if not points:
                continue
            x = average(points)
            if not permitted(x):
                continue
            for v in points:
                p = oracle(v)
                advantage = score(p)-score(q)
                edge_gap = advantage.at(v)
                if edge_gap > 0:
                    t = edge_gap / (2*(edge_gap+abs(advantage.at(x))))
                    inward = tuple((1-t)*a+t*b for a, b in zip(v, x))
                    assert permitted(inward)
                    winner = oracle(inward)
                    assert winner not in previous
                    known.add(winner)
                    break
            if known != previous:
                break
            for v in set(face_samples(forms, points, dim)):
                if permitted(v):
                    p = oracle(v)
                    if p not in previous:
                        known.add(p)
                        break
            if known != previous:
                break
        if known == previous:
            return {
                q: cell + tuple(Constraint(score(q)-score(p), p < q) for p in sorted(known) if q != p)
                for q in sorted(known)
            }


def closure_samples(forms, dim):
    """Enumerate all sign cells of all pair differences for an exhaustive oracle."""
    if not forms:
        return list(face_samples([q.form for q in box(dim)], vertices([q.form for q in box(dim)], dim), dim))
    base = tuple(q.form for q in box(dim))
    samples = set()
    for signs in product([1, -1], repeat=len(forms)):
        walls = base + tuple(Form(s*f.constant, tuple(s*a for a in f.slope))
                             for f, s in zip(forms, signs))
        points = vertices(walls, dim)
        samples.update(face_samples(walls, points, dim))
    return sorted(samples)


def check_local():
    special = [
        Form(-1, (0, 1)), Form(-1, (0, -1)), Form(0, (0, 0)),
        Form(0, (1, 0)), Form(0, (-1, 0)),
    ]
    oracle = candidate_oracle(special)
    result = discover(box(2), special.__getitem__, oracle, 2, initial={0, 1, 3, 4})
    assert 2 in result and oracle((0, 0)) == 2
    assert not any(all(row.accepts(p) for row in result[2]) for p in [(0, 1), (0, -1)])
    one_sided = box(1) + (Constraint(Form(0, (1,)), True),)
    edge_scores = [Form(0, (0,)), Form(1, (-4,))]
    inward_result = discover(one_sided, edge_scores.__getitem__, candidate_oracle(edge_scores), 1)
    assert set(inward_result) == {0, 1}
    assert all(not all(row.accepts((0,)) for row in rows) for rows in inward_result.values())
    rng = Random(521)
    trials = 2
    for _ in range(12):
        scores = [Form(rng.randrange(-2, 3), (rng.randrange(-3, 4), rng.randrange(-3, 4)))
                  for _ in range(3)]
        oracle = candidate_oracle(scores)
        result = discover(box(2), scores.__getitem__, oracle, 2)
        samples = closure_samples([scores[i]-scores[j] for i, j in combinations(range(3), 2)], 2)
        assert set(result) == {oracle(p) for p in samples}
        for point in samples:
            got = [i for i, rows in result.items() if all(row.accepts(point) for row in rows)]
            assert got == [oracle(point)]
        trials += 1
    return trials


@lru_cache(maxsize=None)
def paths(left, right):
    if left == right == 0:
        return ((),)
    choices = []
    for move, a, b in [(0, 1, 1), (1, 1, 0), (2, 0, 1)]:
        if left >= a and right >= b:
            choices.extend((move, *tail) for tail in paths(left-a, right-b))
    return tuple(choices)


def merge(left, right):
    """Pair a candidate with its affine score and produced column sequence."""
    candidate_scores = {}
    outputs = {}
    for path in paths(len(left), len(right)):
        score, output = Form(0, (0,)), []
        i, j = 0, 0
        left_gap, right_gap = ("-",)*len(left[0]), ("-",)*len(right[0])
        for move in path:
            a = left[i] if move != 2 else left_gap
            b = right[j] if move != 1 else right_gap
            output.append(a+b)
            for x, y in product(a, b):
                if x == "-" and y == "-":
                    continue
                if "-" in (x, y):
                    score += Form(-1, (-1,))
                else:
                    score += Form(2 if x == y else -1, (0,))
            i += move != 2
            j += move != 1
        candidate_scores[path], outputs[path] = score, tuple(output)
    def dag_oracle(point):
        left_gap, right_gap = ("-",)*len(left[0]), ("-",)*len(right[0])

        @lru_cache(None)
        def best(i, j):
            if i == len(left) and j == len(right):
                return 0, ()
            candidates = []
            for move, di, dj in [(0, 1, 1), (1, 1, 0), (2, 0, 1)]:
                if i+di > len(left) or j+dj > len(right):
                    continue
                a = left[i] if di else left_gap
                b = right[j] if dj else right_gap
                move_score = sum(
                    (0 if x == y == "-" else -1-point[0] if "-" in (x, y)
                     else 2 if x == y else -1)
                    for x, y in product(a, b)
                )
                tail_score, tail = best(i+di, j+dj)
                candidates.append((move_score+tail_score, (move, *tail)))
            return min(candidates, key=lambda candidate: (-candidate[0], candidate[1]))

        return best(0, 0)[1]

    return candidate_scores, outputs, dag_oracle


def check_progressive():
    # The exact slope breakpoints of all possible two-stage traces form the independent oracle window.
    leaf = lambda s: tuple((c,) for c in s)
    cases = 0
    for x, y, z in product(["AB", "BA", "B"], repeat=3):
        first_scores, first_profiles, first_oracle = merge(leaf(x), leaf(y))
        result = {}
        points = {Fraction(-1), Fraction(1)}
        for score_map in [first_scores] + [merge(p, leaf(z))[0] for p in first_profiles.values()]:
            distinct = set(score_map.values())
            for a, b in combinations(distinct, 2):
                difference = a-b
                if difference.slope[0]:
                    root = -Fraction(difference.constant, difference.slope[0])
                    if -1 < root < 1:
                        points.add(root)
        for first, child_cell in discover(box(1), first_scores.__getitem__, first_oracle, 1).items():
            next_scores, outputs, next_oracle = merge(first_profiles[first], leaf(z))
            for path, cell in discover(child_cell, next_scores.__getitem__, next_oracle, 1).items():
                final = outputs[path]
                assert final not in result
                result[final] = cell
        ordered = sorted(points)
        for p in ordered + [(a+b)/2 for a, b in zip(ordered, ordered[1:])]:
            first = min(first_scores, key=lambda path: (-first_scores[path].at((p,)), path))
            scores, outputs, _ = merge(first_profiles[first], leaf(z))
            expected = outputs[min(scores, key=lambda path: (-scores[path].at((p,)), path))]
            assert [out for out, cell in result.items() if all(q.accepts((p,)) for q in cell)] == [expected]
        cases += 1
    return cases


if __name__ == "__main__":
    print(f"{check_local()} local face cases and {check_progressive()} three-string progressive cases passed.")
