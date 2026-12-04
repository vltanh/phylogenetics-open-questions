"""Independent checks for terminal contraction, candidate balls and the solver."""

from itertools import combinations, permutations, product
from random import Random

from search import adjacencies, ball, canonical, condense, exact_search, expand


def orders(markers):
    a, *tail = markers
    return [(a,) + tuple(x * s for x, s in zip(p, signs))
            for p in permutations(tail) for signs in product((-1, 1), repeat=len(tail))]


def distance(a, b):
    return len(adjacencies(a) - adjacencies(b))


def test_balls_and_contraction():
    genomes = orders([1, 2, 3, 4])
    count = 0
    for a in genomes:
        for radius in range(5):
            assert set(ball(a, radius)) == {b for b in genomes if distance(a, b) <= radius}
        for b in genomes:
            for marker in range(1, 5):
                reduced_a = tuple(x for x in a if abs(x) != marker)
                reduced_b = tuple(x for x in b if abs(x) != marker)
                assert distance(reduced_a, reduced_b) <= distance(a, b)
                count += 1
            reduced, lifts = condense([a, b])
            assert distance(*reduced) == distance(a, b)
            assert [expand(word, lifts) for word in reduced] == [a, b]
    return count


def unrestricted_score(observations, all_states):
    adjs = {word: adjacencies(word) for word in all_states}
    values = {(x, y): len(adjs[x] - adjs[y]) for x in all_states for y in all_states}
    if len(observations) == 3:
        return min(sum(values[x, t] for t in observations) for x in all_states)
    a, *rest = observations
    return min(values[x, a] + values[x, b] + values[x, y] + values[y, c] + values[y, d]
               for b, c, d in permutations(rest)
               for x, y in product(all_states, repeat=2))


def verify_witness(data, result):
    score, vertices, edges, _, _ = result
    assert set(map(canonical, data)) <= vertices
    assert len(edges) == len(vertices) - 1
    assert score == sum(distance(a, b) for a, b in edges)
    seen = {next(iter(vertices))}
    while reach := {b for a, b in edges if a in seen and b not in seen} | {
            a for a, b in edges if b in seen and a not in seen}:
        seen.update(reach)
    assert seen == vertices


def test_unrestricted():
    genomes = orders([1, 2, 3, 4])
    rng = Random(607)
    instances = [
        rng.sample(genomes, n)
        for n in (3, 4) for _ in range(60)
    ]
    num_high_gap = 0
    for rows in instances:
        actual = exact_search(rows)
        verify_witness(rows, actual)
        assert actual[0] == unrestricted_score(rows, genomes)
        num_high_gap += actual[3] >= 5
    return len(instances), num_high_gap


def gap_three(r, conserved=0):
    a = (1, -2, 3, 4, 5, 6)
    b = (1, -3, -2, 4, 5, 6)
    c = (1, 2, 3, 4, -5, 6)
    bits = (r - 3).bit_length()

    def append(core, gray):
        suffix = [7]
        for i in range(bits):
            marker = 8 + 2 * i
            suffix.extend((-marker if gray & (1 << i) else marker, marker + 1))
        suffix.extend(range(8 + 2 * bits, 8 + 2 * bits + conserved))
        return core + tuple(suffix)

    return [append(a, j ^ (j >> 1)) for j in range(r - 2)] + [append(b, 0), append(c, 0)]


def test_sharp_family():
    for r in (3, 20, 64):
        rows = gap_three(r, conserved=40)
        result = exact_search(rows)
        verify_witness(rows, result)
        score, vertices, _, gap, candidates = result
        assert (score, gap, len(vertices)) == (2 * r, 3, r + 1)
        print(f"{r} distinct orders, {candidates} candidate states, exact score {score}")


if __name__ == "__main__":
    count = test_balls_and_contraction()
    print(f"{count} deletion inequalities and 240 exact balls")
    cases, high_gap = test_unrestricted()
    print(f"{cases} unrestricted small reconstructions, {high_gap} have gap at least five")
    test_sharp_family()
