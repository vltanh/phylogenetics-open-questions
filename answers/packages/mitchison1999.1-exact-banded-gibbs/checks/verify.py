"""Compare band certificates and the exact traceback law with direct enumeration."""

from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from band_gibbs import (
    DELETE, MATCH, count_band, forward, sample, sister_profile, terminal_mass,
)


def paths(model, word):
    for matches in combinations(range(len(model.transitions)), len(word)):
        path = tuple(int(i in matches) for i in range(len(model.transitions)))
        weight = F(1)
        previous = MATCH
        j = 0
        for i, state in enumerate(path):
            weight *= model.transitions[i][previous][state]
            if state == MATCH:
                weight *= model.emissions[i][word[j]]
                j += 1
            previous = state
        yield path, weight


def prefix_states(path, band):
    state = (0, MATCH, False)
    vertices = [state]
    for i, chosen in enumerate(path, 1):
        j = state[0] + chosen
        state = (j, chosen, state[2] or (j, chosen) not in band[i])
        vertices.append(state)
    return vertices


def traceback_path_probability(model, word, path, vertices, table, class_mass):
    mass = table[-1][vertices[-1]] / class_mass
    for i, b in enumerate(path):
        src, dest = vertices[i:i + 2]
        local = model.transitions[i][src[1]][b]
        if b == MATCH:
            local *= model.emissions[i][word[src[0]]]
        mass *= table[i][src] * local / table[i + 1][dest]
    return mass


def check_profile(model, word, band, rng):
    M = len(model.transitions)
    rows, off_bound = forward(model, word, band)
    full, _ = forward(model, word, band, full=True)
    all_paths = [(path, weight, prefix_states(path, band)) for path, weight in paths(model, word)]
    in_mass = sum(weight for _, weight, v in all_paths if not v[-1][2])
    other = sum(weight for _, weight, v in all_paths if v[-1][2])
    total = in_mass + other
    assert total > 0
    assert in_mass == terminal_mass(rows, word, False) == terminal_mass(full, word, False)
    assert other == terminal_mass(full, word, True) <= off_bound <= 1
    a = in_mass / (in_mass + off_bound) if in_mass else F(0)
    assert a <= in_mass / total
    for path, weight, vertices in all_paths:
        if weight == 0:
            continue
        if vertices[-1][2]:
            p = (1 - in_mass / total) * traceback_path_probability(model, word, path, vertices, full, other)
        else:
            p = (a + (in_mass / total - a)) * traceback_path_probability(model, word, path, vertices, rows, in_mass)
        assert p == weight / total
    draw, fallback = sample(model, word, band, rng)
    assert draw in {path for path, weight, _ in all_paths if weight > 0}
    return len(all_paths), fallback


def verify():
    rng = Random(2903)
    scenarios = candidates = fallback = 0
    for m in range(7):
        for guide in product((DELETE, MATCH), repeat=m):
            n = sum(guide)
            word = "A" * n
            for e in (F(0), F(1, 100), F(2, 7)):
                model = sister_profile(guide, e)
                all_cells = [{(j, a) for j in range(n + 1) for a in (DELETE, MATCH)} for _ in range(m + 1)]
                random = [{state for state in layer if rng.random() < 0.55} for layer in all_cells]
                random[0].add((0, MATCH))
                for band in (count_band(guide), all_cells, random):
                    count, used_full = check_profile(model, word, band, rng)
                    scenarios += 1
                    candidates += count
                    fallback += used_full
    assert fallback > 0
    for M in (2, 4, 8, 16, 32, 64, 128):
        guide = (MATCH, DELETE) * (M // 2)
        eps = F(1, 8 * M**2)
        model = sister_profile(guide, eps)
        word = "A" * (M // 2)
        table, off_bound = forward(model, word, count_band(guide))
        z = terminal_mass(table, word, False)
        assert z >= (1 - eps) ** (M + len(word))
        assert off_bound <= M * eps
        assert off_bound / (z + off_bound) <= F(1, 6 * M)
        assert sum(map(len, table)) == M + 1
    print(f"Checked {candidates} paths in {scenarios} exact scenarios, "
          f"{fallback} actual fallback draws, and 7 close-leaf sizes.")


if __name__ == "__main__":
    verify()
