"""Check exact fragment lifts, compressed pair-HMM sums, and finite-window quadrature."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json
from math import log, sqrt


STEPS = ((1, 1), (1, 1), (1, 0), (0, 1))


def boundary_matrix(rate_ratio, survival, both_decay):
    """Arribas-Gil's Eq. (2.2) at mean fragment length one in both classes."""
    scaled_beta = (1 - both_decay) / (1 - rate_ratio * both_decay)
    immortal_birth = rate_ratio * scaled_beta
    # The deletion row has this continuous limit at zero evolutionary time.
    no_birth_given_death = F(1) if survival == both_decay == 1 else scaled_beta / (1 - survival)
    next_ancestor = (1 - rate_ratio, rate_ratio * survival, rate_ratio * (1 - survival))
    ordinary = tuple((1 - immortal_birth) * v for v in next_ancestor) + (immortal_birth,)
    deletion = tuple(no_birth_given_death * v for v in next_ancestor) + (1 - no_birth_given_death,)
    assert sum(ordinary) == sum(deletion) == 1
    assert min(ordinary + deletion) >= 0
    return ordinary, ordinary, deletion, ordinary


def boundary_stationary(boundary):
    ordinary, _, deletion, _ = boundary
    occupancy = ordinary[2] / (1 + ordinary[2] - deletion[2])
    result = tuple((1 - occupancy) * start + occupancy * after_delete
                   for start, after_delete in zip(ordinary, deletion))
    assert sum(result) == 1
    assert tuple(sum(result[a] * boundary[a][b] for a in range(4)) for b in range(4)) == result
    return result


def expand(fast):
    return (((F(1), F(1, 3)),), fast, fast, fast)


def stationary(boundary, classes):
    visits = boundary_stationary(boundary)
    raw = {(kind, j): visits[kind] * weight / (1 - cont)
           for kind, entries in enumerate(classes) for j, (weight, cont) in enumerate(entries)}
    total = sum(raw.values())
    return {state: weight / total for state, weight in raw.items()}


def emission(kind, x, y, i, j):
    if kind >= 2:
        return F(1, 2)
    if kind == 0:
        return F(9 if x[i - 1] == y[j - 1] else 1, 20)
    return F(3 if x[i - 1] == y[j - 1] else 2, 10)


def forward(boundary, classes, initial, x, y, compressed):
    """The compressed route never forms a matrix in the number of subtypes."""
    n, m = len(x), len(y)
    cells = {}
    out = {}
    for i in range(n + 1):
        for j in range(m + 1):
            values = {}
            exits = [0] * 4
            for b, (di, dj) in enumerate(STEPS):
                if i < di or j < dj:
                    continue
                previous = (i - di, j - dj)
                prev_values = cells.get(previous, {})
                emit = emission(b, x, y, i, j)
                if compressed and previous != (0, 0):
                    carry = sum(out[previous][a] * boundary[a][b] for a in range(4))
                for t, (weight, continuation) in enumerate(classes[b]):
                    dest = b, t
                    if previous == (0, 0):
                        value = initial[dest]
                    elif compressed:
                        value = continuation * prev_values.get(dest, 0) + weight * carry
                    else:
                        value = 0
                        for (a, s), prev in prev_values.items():
                            r = classes[a][s][1]
                            transition = (1 - r) * boundary[a][b] * weight + (r if dest == (a, s) else 0)
                            value += prev * transition
                    values[dest] = emit * value
                    exits[b] += emit * value * (1 - continuation)
            cells[i, j] = values
            out[i, j] = exits
    return (sum(cells[n, m].values()) if n + m else F(1)), cells


def exact_history_counts(boundary, classes, initial, x, y):
    """Enumerate each continuation and reset separately on a short alignment grid."""
    total = defaultdict(F)
    n, m = len(x), len(y)
    if n == m == 0:
        total['mass'] = F(1)
        return total
    for state, first_weight in initial.items():
        kind, _ = state
        i, j = STEPS[kind]
        if i > n or j > m:
            continue
        stack = [(state, i, j, first_weight * emission(kind, x, y, i, j), [('init', state)])]
        while stack:
            source, a, d, weight, counts = stack.pop()
            if (a, d) == (n, m):
                total['mass'] += weight
                for key in counts:
                    total[key] += weight
                continue
            kind, tag = source
            r = classes[kind][tag][1]
            actions = [(source, r, ('stay', source))]
            actions += [((k, t), (1 - r) * boundary[kind][k] * w, ('reset', source, (k, t)))
                        for k, group in enumerate(classes) for t, (w, _) in enumerate(group)]
            for target, trans, key in actions:
                k, _ = target
                u, v = STEPS[k]
                if a + u <= n and d + v <= m:
                    stack.append((target, a + u, d + v,
                                  weight * trans * emission(k, x, y, a + u, d + v), counts + [key]))
    return total


def backward_counts(boundary, classes, initial, x, y):
    """Compressed backward passes and the sufficient statistics used by EM."""
    likelihood, rows = forward(boundary, classes, initial, x, y, True)
    n, m = len(x), len(y)
    backward = {}
    total = defaultdict(F)
    total['mass'] = likelihood
    for i in reversed(range(n + 1)):
        for j in reversed(range(m + 1)):
            future = {}
            grouped = [0] * 4
            for b, (di, dj) in enumerate(STEPS):
                downstream = i + di, j + dj
                for t, (w, _) in enumerate(classes[b]):
                    state = b, t
                    value = (emission(b, x, y, *downstream) * backward[downstream][state]
                             if downstream in backward else F(0))
                    future[state] = value
                    grouped[b] += w * value
            weights = {}
            for a, group in enumerate(classes):
                reset_future = sum(boundary[a][b] * grouped[b] for b in range(4))
                for s, (_, r) in enumerate(group):
                    state = a, s
                    weights[state] = 1 if (i, j) == (n, m) else (
                        r * future[state] + (1 - r) * reset_future)
                    prefix = rows[i, j].get(state, 0)
                    total['continue', state] += prefix * r * future[state]
                    total['exit', state] += prefix * (1 - r) * reset_future
                    for b in range(4):
                        total['transition', a, b] += prefix * (1 - r) * boundary[a][b] * grouped[b]
            for b in range(4):
                incoming = sum(boundary[a][b] * sum(
                    rows[i, j].get((a, s), 0) * (1 - r)
                    for s, (_, r) in enumerate(classes[a])) for a in range(4))
                for t, (w, _) in enumerate(classes[b]):
                    state = b, t
                    total['entry', state] += incoming * w * future[state]
            backward[i, j] = weights
    for state, weight in initial.items():
        a, _ = state
        i, j = STEPS[a]
        total['init', state] = (weight * emission(a, x, y, i, j) * backward[i, j][state]
                                if (i, j) in backward else 0)
    return total


def collapsed(boundary, classes, x, y, continuous):
    """Sum runs using exact moments for base Beta(1,2), length-biased uniform."""
    n, m = len(x), len(y)
    visits = boundary_stationary(boundary)
    mean = [sum(w / (1 - r) for w, r in group) for group in classes]
    if continuous:
        mean[1:] = [F(2)] * 3
    normalization = sum(v * mu for v, mu in zip(visits, mean))

    def run(kind, length, initial, exited):
        if continuous and kind != 0:
            j = length - 1
            if initial:
                return F(2, j + 1) if not exited else 2 * (F(1, j + 1) - F(1, j + 2))
            if exited:
                return 2 * (F(1, j + 1) - 2 * F(1, j + 2) + F(1, j + 3))
            return 2 * (F(1, j + 1) - F(1, j + 2))
        return sum(w * r ** (length - 1) * ((1 - r) if exited else 1) /
                   ((1 - r) if initial else 1) for w, r in classes[kind])

    def visit(kind, i, j, initial=False):
        di, dj = STEPS[kind]
        result = 0
        emissions = 1
        length = 0
        while i + di <= n and j + dj <= m:
            i, j = i + di, j + dj
            length += 1
            emissions *= emission(kind, x, y, i, j)
            if (i, j) == (n, m):
                result += emissions * run(kind, length, initial, False)
            else:
                result += emissions * run(kind, length, initial, True) * sum(
                    boundary[kind][k] * visit(k, i, j) for k in range(4))
        return result

    return sum(weight / normalization * visit(k, 0, 0, True)
               for k, weight in enumerate(visits)) if n + m else 1


def fit_example(boundary, initial_fast):
    """One-dimensional legal GEM steps with the length-biased starting law."""
    pairs = [((0,) * n, (0,) * m) for n, m in ((6, 1), (8, 2), (1, 5), (4, 4))]

    def likelihood(fast):
        classes = expand(fast)
        initial = stationary(boundary, classes)
        return sum(log(float(forward(boundary, classes, initial, x, y, True)[0]))
                   for x, y in pairs)

    fast = initial_fast
    curve = [likelihood(fast)]
    for sweep in range(4):
        classes = expand(fast)
        initial = stationary(boundary, classes)
        totals = defaultdict(F)
        for x, y in pairs:
            stats = backward_counts(boundary, classes, initial, x, y)
            for key, val in stats.items():
                if key != 'mass':
                    totals[key] += val / stats['mass']

        def objective(candidate):
            new_classes = expand(candidate)
            pi = stationary(boundary, new_classes)
            score = 0.0
            for a, group in enumerate(new_classes):
                for j, (prob, continued) in enumerate(group):
                    state = a, j
                    for key, param in [('init', pi[state]), ('entry', prob),
                                       ('continue', continued), ('exit', 1 - continued)]:
                        count = totals[key, state]
                        if count:
                            if param == 0:
                                return float('-inf')
                            score += float(count) * log(float(param))
            return score

        (q, short), (_, long) = fast
        options = [fast]
        for amount in (-F(1, 20 * (sweep + 1)), F(1, 20 * (sweep + 1))):
            for w, a, b in [(q + amount, short, long), (q, short + amount, long),
                            (q, short, long + amount)]:
                if 0 < w < 1 and 0 <= a < b < 1:
                    options.append(((w, a), (1 - w, b)))
        fast = max(options, key=objective)
        curve.append(likelihood(fast))
        assert curve[-1] + 1e-12 >= curve[-2]
    assert curve[-1] > curve[0]
    return [round(a, 9) for a in curve]



def verify_boundaries():
    # Exact rates are chosen with en bloc attenuations x^death and x^(death-birth).
    for death in range(1,6):
        for birth in range(death):
            for x in (F(1,5),F(1,2),F(4,5),F(1)):
                boundary = boundary_matrix(F(birth,death),x**death,x**(death-birth))
                visits = boundary_stationary(boundary)
                assert min(visits) >= 0
                if birth == 0:
                    assert visits == (1,0,0,0)
                if x == 1:
                    assert visits[2:] == (0,0)
    boundary = boundary_matrix(F(1,2),F(1,4),F(1,2))
    zero_continuation = expand(((F(1,3),F(0)),(F(2,3),F(2,3))))
    initial = stationary(boundary,zero_continuation)
    for x,y in (((),()),((0,),()),((),(1,)),((0,),(1,)),((0,0),(0,))):
        direct = exact_history_counts(boundary,zero_continuation,initial,x,y)
        compressed = backward_counts(boundary,zero_continuation,initial,x,y)
        assert direct['mass'] == compressed['mass']
        assert compressed['continue',(1,0)] == 0
        assert compressed['continue',(2,0)] == 0
        assert compressed['continue',(3,0)] == 0
    curve = fit_example(boundary,zero_continuation[1])
    assert curve[-1] >= curve[0]

    # Two distinct complete-gap mechanisms have the same geometric continuation.
    models = ((F(1,2),F(1,3)),(F(1,3),F(1,2)))
    assert {b+r-b*r for b,r in models} == {F(2,3)}

    # The two Gauss nodes satisfy r^2 = r - 1/6, so paired moments are rational.
    gauss_moment = [F(1),F(1,2)]
    for _ in range(2,6):
        gauss_moment.append(gauss_moment[-1]-gauss_moment[-2]/6)
    assert gauss_moment[:4] == [F(1,k+1) for k in range(4)]
    assert gauss_moment[4] != F(1,5)

def verify():
    verify_boundaries()
    ratio, survival, decay = F(1, 2), F(1, 4), F(1, 2)
    boundary = boundary_matrix(ratio, survival, decay)
    families = (((F(1), F(2, 3)),), ((F(2, 5), F(1, 4)), (F(3, 5), F(4, 5))),
                ((F(1, 5), F(1, 7)), (F(1, 5), F(4, 7)), (F(3, 5), F(8, 9))))
    words = [word for size in range(4) for word in product(range(2), repeat=size)]
    comparisons = moment_comparisons = counts = 0
    for fast in families:
        classes = expand(fast)
        initial = stationary(boundary, classes)
        assert sum(initial.values()) == 1
        for x, y in product(words, repeat=2):
            observed = forward(boundary, classes, initial, x, y, True)[0]
            assert observed == forward(boundary, classes, initial, x, y, False)[0]
            comparisons += 1
    classes = expand(families[1])
    initial = stationary(boundary, classes)
    for x, y in product(words[:7], repeat=2):
        if not (x or y):
            continue
        brute = exact_history_counts(boundary, classes, initial, x, y)
        compressed = backward_counts(boundary, classes, initial, x, y)
        assert compressed['mass'] == brute['mass']
        for key, weight in brute.items():
            if key == 'mass':
                continue
            if key[0] == 'reset':
                _, a, b = key
                assert compressed['exit', a] >= weight and compressed['entry', b] >= weight
        aggregate = defaultdict(F)
        for key, w in brute.items():
            if key == 'mass':
                aggregate[key] = w
            elif key[0] == 'reset':
                _, a, b = key
                aggregate['exit', a] += w
                aggregate['entry', b] += w
                aggregate['transition', a[0], b[0]] += w
            elif key[0] == 'stay':
                aggregate['continue', key[1]] += w
            else:
                aggregate[key] += w
        assert dict((k, v) for k, v in compressed.items() if v) == dict((k, v) for k, v in aggregate.items() if v)
        counts += 1
    left = (1 - 1 / sqrt(3)) / 2
    right = 1 - left
    quadrature = expand(((1 - left, left), (1 - right, right)))
    for x, y in product(words, repeat=2):
        if len(x) + len(y) <= 3:
            continuous = collapsed(boundary, quadrature, x, y, True)
            discrete = collapsed(boundary, quadrature, x, y, False)
            assert abs(continuous - discrete) < 1e-14
            moment_comparisons += 1
    assert all(abs((left ** j + right ** j) / 2 - 1 / (j + 1)) < 1e-14 for j in range(4))
    assert abs((left ** 4 + right ** 4) / 2 - 1 / 5) > 1e-4
    return {'geometric_forward_comparisons': comparisons, 'history_count_comparisons': counts,
            'finite_window_beta_geometric_comparisons': moment_comparisons,
            'quadrature_components': 2, 'maximum_total_letters_for_quadrature_check': 3,
            'stationary_gem_log_likelihood': fit_example(boundary, families[1])}


if __name__ == '__main__':
    print(json.dumps(verify(), indent=2, sort_keys=True))
