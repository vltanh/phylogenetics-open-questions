"""Exhaustive path and composition checks on synthetic pair-HMM observations."""

from itertools import product
from random import Random

from focal_fusion import (Chain, MarkovLaw, Q, best_supported, collapse, combine,
                          fuse_exact, linear_marginal_pool, marginal_map, markov_certificate,
                          markov_map, markovize)
from synthetic import biased_source, fair_prior, pair_lattice, parity_source, path_law


def paths_by_word(arcs, start, end):
    out = {}
    for u, v, weight, label in arcs:
        out.setdefault(u, []).append((v, weight, label))
    weights = {}

    def visit(u, word, weight):
        if u == end:
            weights[word] = weights.get(word, Q(0)) + weight
        else:
            for v, factor, label in out.get(u, ()):
                next_word = word if label is None else (*word, label)
                visit(v, next_word, weight * factor)

    visit(start, (), Q(1))
    return weights


def direct_marginals(weights, n):
    total = sum(weights.values(), Q(0))
    positions = tuple(tuple(sum(w for z, w in weights.items() if z[i] == a) / total
                            for a in range(2)) for i in range(n))
    gamma = tuple(tuple(tuple(sum(w for z, w in weights.items() if z[i:i + 2] == (a, b)) / total
                              for b in range(2)) for a in range(2)) for i in range(n - 1))
    return positions, gamma


def verify_lattice():
    checked = 0
    for n, m, companion in product(range(1, 5), range(5), (False, True)):
        if not companion and m > n:
            continue
        positions, arcs = pair_lattice(n, m, companion)
        end = len(positions) - 1
        chain = collapse(positions, arcs, 0, end, 2)
        literal = paths_by_word(arcs, 0, end)
        assert chain.marginals() == direct_marginals(literal, n)
        law = markovize(*chain.marginals())
        for word in product(range(2), repeat=n):
            assert chain.weight(word) == literal.get(word, Q(0))
            checked += 1
        direct = all(mass / sum(literal.values()) == law.weight(word)
                     for word, mass in literal.items())
        assert markov_certificate(chain)[0] == direct
    return checked


def decode_literal(law, positions, gamma, transition):
    def gain(word):
        if transition:
            return sum(gamma[i][a][b] for i, (a, b) in enumerate(zip(word, word[1:])))
        return sum(positions[i][a] for i, a in enumerate(word))
    return max((gain(word), word) for word, mass in law.items() if mass)


def verify_fusion():
    prior = fair_prior(3)
    other = biased_source()
    first = parity_source(1)
    second = parity_source(-1)
    projected = first.marginals()
    assert projected == second.marginals()
    for index, source in enumerate((first, second)):
        fused, fast = fuse_exact((source, other), prior)
        assert not fast
        expected = {(0, 1, 1), (1, 1, 1)}
        literal = {word: source.weight(word) * other.weight(word) / prior.weight(word)
                   for word in product(range(2), repeat=3)}
        assert {word for word, p in literal.items() if p == max(literal.values())} == {
            (int(bool(index)), 1, 1)
        }
        assert {max((p, word) for word, p in literal.items())[1]} <= expected
        norm = sum(literal.values(), Q(0))
        assert marginal_map(fused) == (max(literal.values()) / norm, (int(bool(index)), 1, 1))
        messages = fused.messages()[1]
        assert all(fused.weight(word) / messages == p / norm for word, p in literal.items())
        positions, gamma = direct_marginals(literal, 3)
        assert positions[0][1] == (Q(19, 50) if index == 0 else Q(31, 50))
        for transition in (False, True):
            _, word = best_supported(fused, "transition" if transition else "state")
            assert word == (int(bool(index)), 1, 1)
            assert word == decode_literal(literal, positions, gamma, transition)[1]
        pool = linear_marginal_pool((source, other), (Q(1, 3), Q(2, 3)))
        average = tuple(tuple(Q(1, 3) * a + Q(2, 3) * b for a, b in zip(p, q))
                        for p, q in zip(projected[0], other.marginals()[0]))
        assert pool.lift().marginals()[0] == average

    fast, used = fuse_exact((other, other), prior)
    slow = combine((other, other), prior)
    assert used and fast.marginals() == slow.marginals()
    assert markov_map(fast)[1] == (1, 1, 1)


def verify_prior():
    prior = MarkovLaw((Q(2, 3), Q(1, 3)),
                      (((Q(1, 4), Q(3, 4)), (Q(0), Q(1))),
                       ((Q(3, 5), Q(2, 5)), (Q(1, 6), Q(5, 6)))))
    words = tuple(product(range(2), repeat=3))
    likelihoods = [
        {word: Q(2 + word[0], 3) * Q(1 + word[2], 2) for word in words},
        {word: Q(1 + word[1], 2) * Q(3 - word[2], 3) for word in words},
    ]
    sources = tuple(path_law({z: prior.weight(z) * likes[z] for z in words})
                    for likes in likelihoods)
    fast, used = fuse_exact(sources, prior)
    slow = combine(sources, prior)
    assert used
    expected = {z: prior.weight(z) * likelihoods[0][z] * likelihoods[1][z] for z in words}
    norm = sum(expected.values())
    for solution in (fast, slow):
        normalizer = solution.messages()[1]
        assert all(solution.weight(z) / normalizer == w / norm for z, w in expected.items())
    try:
        combine((biased_source(),), prior)
    except ValueError as exc:
        assert "zero-prior" in str(exc)
    else:
        raise AssertionError("zero prior support conflict not detected")


def verify_random():
    rng = Random(821)
    words = 0
    for _ in range(50):
        n = rng.randrange(1, 5)
        w = rng.randrange(1, 4)

        def matrix():
            return tuple(tuple(Q(rng.randrange(3)) for _ in range(w)) for _ in range(w))

        chain = Chain((Q(1),) * w, tuple((matrix(), matrix()) for _ in range(n)), (Q(1),) * w)
        observed = {word: chain.weight(word) for word in product(range(2), repeat=n)}
        total = sum(observed.values())
        if not total:
            continue
        positions, gamma = direct_marginals(observed, n)
        law = markovize(positions, gamma)
        assert chain.marginals() == (positions, gamma)
        assert markov_certificate(chain)[0] == all(
            probability / total == law.weight(word) for word, probability in observed.items()
        )
        for transition in (False, True):
            assert best_supported(chain, "transition" if transition else "state") == decode_literal(
                observed, positions, gamma, transition
            )
        mass, word = marginal_map(chain)
        assert observed[word] == max(observed.values()) == mass * total
        words += len(observed)
    return words


def verify_exact_integer_transfers():
    layer = (
        ((2, 1), (0, 3)),
        ((1, 0), (2, 2)),
    )
    chain = Chain((1, 2), (layer,) * 3, (3, 1))
    positions, gamma = chain.marginals()
    assert all(isinstance(value, Q) for row in positions for value in row)
    observed = {}
    for word in product(range(2), repeat=3):
        observed[word] = sum(
            (1, 2)[u] * layer[word[0]][u][v] * layer[word[1]][v][w]
            * layer[word[2]][w][x] * (3, 1)[x]
            for u, v, w, x in product(range(2), repeat=4)
        )
    exact = {word: Q(value) for word, value in observed.items()}
    assert (positions, gamma) == direct_marginals(exact, 3)
    candidate = markovize(positions, gamma)
    assert markov_certificate(chain)[0] == all(
        candidate.weight(word) == Q(value, sum(observed.values()))
        for word, value in observed.items()
    )
    truncated = MarkovLaw(candidate.first, candidate.transitions[:-1])
    assert markov_certificate(chain, truncated) == (False, ())


def main():
    counts = verify_lattice()
    verify_fusion()
    verify_prior()
    verify_exact_integer_transfers()
    words = verify_random()
    print(f"{counts} explicit focal words checked against independently traversed pair-HMM lattices.")
    print(f"{words} finite hidden-chain words checked for Markov tests and supported loss decoders.")
    print("Identical-gamma ambiguity for MAP, state and transition decisions verified.")


if __name__ == "__main__":
    main()
