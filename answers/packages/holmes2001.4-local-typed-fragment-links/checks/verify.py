"""Compare the finite-state local likelihood to direct fragment and flank sums."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, prod

from local_fragments import inflate, inference


CLASSES = {"slow": Q(1, 3), "fast": Q(2, 3)}
BACKGROUND = {(0,): Q(1, 2), (1,): Q(1, 2)}


def tkf_pair():
    """Stationary reduced TKF91, Fig. 1.7b/Table 1.1, lambda=1, mu=2, t=log(2)."""
    root_continue = Q(1, 2)
    e_to_birth_minus_death_t = Q(1, 2)
    survives = Q(1, 4)
    beta = (1 - e_to_birth_minus_death_t) / (2 - e_to_birth_minus_death_t)
    b, e = beta, 2 * beta
    n = (1 - survives - e) * (1 - b)
    h = survives * (1 - b)
    merge = n + e * (1 - b)
    regular = (root_continue * h, b, root_continue * merge,
               (1 - b) * (1 - root_continue))
    after_deletion = (e * h * root_continue / merge, n / merge, e * root_continue,
                      e * (1 - b) * (1 - root_continue) / merge)
    states = ("M", "I", "D", "E")
    token = {(source, target): mass for source in ("B", "M", "I")
             for target, mass in zip(states, regular)}
    token.update({("D", dest): mass for dest, mass in zip(states, after_deletion)})
    return token, {"M": (0, 1), "I": (1,), "D": (0,)}


def three_tip_fixture():
    """A second finite token machine to exercise three unequal prefix coordinates."""
    occupancy = {"A": (0, 1, 2), "B0": (0, 2), "C": (1,), "D": (0,)}
    after = {"A": Q(1, 7), "B0": Q(2, 7), "C": Q(1, 7),
             "D": Q(1, 7), "E": Q(2, 7)}
    token = {(x, y): mass for x in ("B", *occupancy) for y, mass in after.items()}
    return token, occupancy


def emission_tables(occupancy):
    """Stationary reversible binary star emissions, with a shared slow or fast class."""
    tables = {}
    for state, subset in occupancy.items():
        tables[state] = {}
        for rate_class, keep in (("slow", Q(7, 8)), ("fast", Q(5, 8))):
            columns = product((0, 1), repeat=len(subset))
            distribution = {
                letters: sum(Q(1, 2) * prod(keep if x == root else 1 - keep for x in letters)
                             for root in (0, 1))
                for letters in columns
            }
            tables[state][rate_class] = subset, distribution
    return tables


def core_direct(sequences, token, emissions, rho):
    lengths = tuple(map(len, sequences))

    @lru_cache(maxsize=None)
    def follow(old, offsets):
        total = token[old, "E"] if offsets == lengths else Q(0)
        for dest in emissions:
            subset = next(iter(emissions[dest].values()))[0]
            capacity = min(lengths[i] - offsets[i] for i in subset)
            for width in range(1, capacity + 1):
                columns = [tuple(sequences[i][offsets[i] + j] for i in subset)
                           for j in range(width)]
                mass = sum(prior * prod(emissions[dest][c][1][col] for col in columns)
                           for c, prior in CLASSES.items())
                advanced = tuple(k + width * (i in subset) for i, k in enumerate(offsets))
                total += (token[old, dest] * (1 - rho) * rho**(width - 1)
                          * mass * follow(dest, advanced))
        return total

    return follow("B", (0,) * len(sequences))


def local_direct(sequences, token, emissions, rho, prefixes, suffixes):
    segments = []
    for seq, (left, pi), (right, eta) in zip(sequences, prefixes, suffixes):
        parts = []
        for a in range(len(seq) + 1):
            for b in range(a, len(seq) + 1):
                weight = (1 - left) * left**a * prod(pi[(x,)] for x in seq[:a])
                weight *= (1 - right) * right**(len(seq) - b) * prod(eta[(x,)] for x in seq[b:])
                parts.append((seq[a:b], weight, a, b))
        segments.append(parts)
    total = Q(0)
    boundary = defaultdict(Q)
    for parts in product(*segments):
        mass = prod(weight for _, weight, _, _ in parts)
        mass *= core_direct(tuple(core for core, _, _, _ in parts), token, emissions, rho)
        if not mass:
            continue
        total += mass
        for i, (_, _, a, b) in enumerate(parts):
            boundary["left", i, a] += mass
            boundary["right", i, b] += mass
    return total, {key: mass / total for key, mass in boundary.items()}


def verify():
    evaluated = 0
    for tips, source in ((2, tkf_pair), (3, three_tip_fixture)):
        token, occupancy = source()
        emissions = emission_tables(occupancy)
        prefixes = [(Q(i + 1, 5), BACKGROUND) for i in range(tips)]
        different = {(0,): Q(1, 3), (1,): Q(2, 3)}
        suffixes = [(Q(1, 4), different) for _ in range(tips)]
        words = [(), (0,), (1,), (0, 1), (1, 0), (1, 1)] if tips == 2 else [(), (1,), (0, 1)]
        for rho in (Q(0), Q(1, 3), Q(2, 3)):
            machine, start, end = inflate(token, emissions, CLASSES, rho, prefixes, suffixes)
            for sequences in product(words, repeat=tips):
                observed, boundaries, classes = inference(
                    machine, start, end, sequences, posteriors=True
                )
                expected, direct_boundaries = local_direct(
                    sequences, token, emissions, rho, prefixes, suffixes
                )
                assert observed == expected, (tips, sequences, rho, observed, expected)
                assert boundaries == direct_boundaries
                for i, seq in enumerate(sequences):
                    expected_coverage = sum(
                        pos * prob * (1 if stage == "right" else -1)
                        for (stage, leaf, pos), prob in boundaries.items() if leaf == i
                    )
                    assert expected_coverage == sum(
                        prob for (leaf, _, _), prob in classes.items() if leaf == i
                    )
                evaluated += 1

    gap_checks = 0
    token, _ = tkf_pair()
    for state, rho in product(("I", "D"), (Q(0), Q(1, 3), Q(2, 3))):
        b = token[state, state]
        for length in range(1, 13):
            expanded = sum(comb(length - 1, k - 1) * b**(k - 1)
                           * (1 - rho)**k * rho**(length - k)
                           for k in range(1, length + 1))
            alpha = rho + (1 - rho) * b
            assert expanded == (1 - rho) * alpha**(length - 1)
            assert (alpha - b) / (1 - b) == rho
            gap_checks += 1

    g = emission_tables({"M": (0, 1)})["M"]
    match = {c: sum(g[c][1][(i, i)] for i in (0, 1)) for c in CLASSES}
    covariance = sum(p * match[c]**2 for c, p in CLASSES.items())
    covariance -= sum(p * match[c] for c, p in CLASSES.items())**2
    assert covariance > 0
    print(f"{evaluated} exact local likelihood and boundary-posterior fixtures and {gap_checks} affine-gap identities")
    print(f"Positive within-fragment match covariance {covariance}")


if __name__ == "__main__":
    verify()
