"""Independent exact word and path tests for the calibration and hardness constructions."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from random import Random

from calibrate import AcceptedPaths, Arc, dyadic_log_ceil, length_word_weights, score_weights


UNIFORM = (Q(1, 2), Q(1, 2))


def plant_rows(n, clauses, eta, failures_only=False):
    for variables, forbidden in clauses:
        for local in product(range(2), repeat=3):
            if (local == forbidden) != failures_only:
                continue
            yield tuple(
                UNIFORM if i not in variables else
                ((1 - eta, eta) if local[variables.index(i)] == 0 else (eta, 1 - eta))
                for i in range(n)
            )


def profile(n, rows, retain, flank=None):
    """Explicit all-match and all-delete chains, with optional geometric flanks."""
    graph = [[]]

    def vertex():
        graph.append([])
        return len(graph) - 1

    def connect(source, destination, probability=Q(1), symbol=None):
        if probability:
            graph[source].append(Arc(destination, symbol, probability))

    def emit(source, destination, distribution, scale=Q(1)):
        for letter, probability in enumerate(distribution):
            connect(source, destination, probability * scale, letter)

    length = n + 1
    if flank is not None:
        head = [0] + [vertex() for _ in range(length)]
        for a, b in zip(head, head[1:]):
            emit(a, b, UNIFORM, flank)
        core = vertex()
        for a in head:
            connect(a, core, 1 - flank)
    else:
        core = 0
    frontier = [vertex()]
    emit(core, frontier[0], UNIFORM)
    for distributions in rows:
        matches = [vertex() for _ in range(n + 1)]
        deletes = [vertex() for _ in range(n + 1)]
        for a in frontier:
            connect(a, matches[0], retain)
            connect(a, deletes[0], 1 - retain)
        for j, row in enumerate(distributions):
            emit(matches[j], matches[j + 1], row)
            connect(deletes[j], deletes[j + 1])
        frontier = [matches[-1], deletes[-1]]
    if flank is not None:
        tail = [vertex() for _ in range(length + 1)]
        for a in frontier:
            connect(a, tail[0])
        for a, b in zip(tail, tail[1:]):
            emit(a, b, UNIFORM, flank)
        terminal = vertex()
        for a in tail:
            connect(a, terminal, 1 - flank)
    else:
        terminal = vertex()
        for a in frontier:
            connect(a, terminal)
    return graph


def truth(x, clauses):
    return all(tuple(x[i] for i in variables) != forbidden for variables, forbidden in clauses)


def check_hardness():
    random = Random(200807)
    checks = 0
    contradictory = tuple(((0, 1, 2), bits) for bits in product(range(2), repeat=3))
    for n in (3, 4, 5):
        instances = [contradictory]
        places = tuple(combinations(range(n), 3))
        for m in (1, 2, 4, 6):
            instances.extend(tuple((random.choice(places), tuple(random.randrange(2) for _ in range(3)))
                                   for _ in range(m)) for _ in range(3))
        for clauses in instances:
            m = len(clauses)
            block_count = 7 * m
            eta = Q(1, 8 * m)
            rows = list(plant_rows(n, clauses, eta))
            p1 = (1 - Q(1, block_count)) ** (block_count - 1)
            p0 = p1 * (1 - Q(1, block_count))
            theta = Q(8, 7) * (1 - Q(1, 2 * m))
            length = n + 1
            f = Q(length, length + 2)
            g0 = (1 - f) ** 2 * length * f**n * p0
            g1 = (1 - f) ** 2 * p1
            global_graph = profile(n, rows, Q(1, block_count))
            glocal_graph = profile(n, rows, Q(1, block_count), flank=f)
            assert length_word_weights(global_graph, length)[0] == p1
            assert length_word_weights(glocal_graph, length)[0] == g0 + g1
            veto = profile(n, list(plant_rows(n, clauses, Q(0), failures_only=True)), Q(1, 2))
            likelihood_mass = Q(0)
            for word in product(range(2), repeat=length):
                x = word[1:]
                noisy_failure = sum(
                    prod(1 - eta if x[i] == bit else eta for i, bit in zip(variables, bad))
                    for variables, bad in clauses
                )
                actual = length_word_weights(global_graph, length, word)[0] * 2**length / p1
                glocal = length_word_weights(glocal_graph, length, word)[0] * 2**length / (g0 + g1)
                assert actual == Q(8, 7) * (1 - noisy_failure / m)
                assert glocal == (g0 + g1 * actual) / (g0 + g1)
                assert abs(theta - actual) >= Q(1, 7 * m)
                assert (actual >= theta) == truth(x, clauses)
                assert (glocal >= (g0 + g1 * theta) / (g0 + g1)) == truth(x, clauses)
                best = length_word_weights(veto, length, word)[1] * 2**length / Q(m, 2**m)
                assert (best >= Q(8, m)) == (not truth(x, clauses))
                likelihood_mass += actual / 2**length
                checks += 3
            assert likelihood_mass == 1
    return checks


def check_calibration():
    rng = Random(807)
    background = (Q(1, 3), Q(2, 3))
    comparisons = 0
    for eta in (Q(0), Q(1, 10)):
        clauses = (((0, 1, 2), (0, 0, 0)), ((0, 1, 2), (1, 1, 1)))
        length = 4
        graph = profile(3, list(plant_rows(3, clauses, eta, failures_only=True)), Q(1, 2))
        total = length_word_weights(graph, length)[0]
        words = tuple(product(range(2), repeat=length))
        weights = {word: prod(background[a] for a in word) for word in words}
        real_v = {word: length_word_weights(graph, length, word)[1] / (weights[word] * total)
                  for word in words}
        max_path = max(real_v.values())
        for q in (1, 3, 7):
            for theta in (Q(1, 4), Q(1), Q(2), max_path, max_path + 1):
                cutoff = dyadic_log_ceil(total * theta, q)
                lower = AcceptedPaths(graph, length, background,
                                      score_weights(graph, background, q), cutoff)
                upper = AcceptedPaths(graph, length, background,
                                      score_weights(graph, background, q, higher=True), cutoff)
                lows = {w: lower.multiplicity(w) for w in words}
                ups = {w: upper.multiplicity(w) for w in words}
                for w in words:
                    assert int(lows[w] > 0) <= int(real_v[w] >= theta) <= int(ups[w] > 0)
                    comparisons += 1
                for engine, counts in ((lower, lows), (upper, ups)):
                    u = sum(weights[w] * counts[w] for w in words)
                    p = sum(weights[w] for w in words if counts[w])
                    assert engine.incidences == u
                    binary_codes = sum(
                        counts[tuple(int(z != 0) for z in code)] > 0
                        for code in product(range(3), repeat=length)
                    )
                    assert Q(binary_codes, 3**length) == p
                    if u:
                        sample = engine.sample(rng)
                        assert counts[sample] == engine.multiplicity(sample) > 0
                        mean = sum(weights[w] * counts[w] / u * u / counts[w]
                                   for w in words if counts[w])
                        second_moment = sum(weights[w] * counts[w] / u * (u / counts[w]) ** 2
                                            for w in words if counts[w])
                        assert mean == p and second_moment <= u * p
                        if engine is upper:
                            predicate = lambda w: real_v[w] >= theta
                            confirmed = engine.sample_then_test(rng, predicate)
                            assert confirmed is None or predicate(confirmed)
                            exact = sum(weights[w] for w in words if predicate(w))
                            retention = sum(weights[w] * counts[w] / u / counts[w]
                                            for w in words if predicate(w))
                            assert retention == exact / u
    return comparisons


def check_lattice():
    clauses = (((0, 1, 2), (0, 0, 0)), ((0, 1, 2), (1, 1, 1)))
    length = 4
    machine = profile(3, list(plant_rows(3, clauses, Q(0), failures_only=True)), Q(1, 2))
    normalization = length_word_weights(machine, length)[0]
    lower = score_weights(machine, UNIFORM, 1)
    upper = score_weights(machine, UNIFORM, 1, higher=True)
    assert lower == upper
    comparisons = 0
    for theta in (Q(1, 8), Q(1), Q(4), Q(17, 4)):
        accept = AcceptedPaths(machine, length, UNIFORM, lower,
                               dyadic_log_ceil(theta * normalization, 1))
        for word in product(range(2), repeat=length):
            v = length_word_weights(machine, length, word)[1] * 2**length / normalization
            assert (accept.multiplicity(word) > 0) == (v >= theta)
            comparisons += 1
    return comparisons


if __name__ == "__main__":
    calibrated = check_calibration()
    hardened = check_hardness()
    print(f"Checked {calibrated} rounded and {check_lattice()} lattice word thresholds, "
          f"and {hardened} ordered-profile tail identities.")
