"""Independent ancestral-state sums, shared-parameter fits and ranking checks."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from score import score_table
from shared import fit_shared


def substitution(r, p, a, b):
    return p if a != b else 1 - (r - 1) * p


def check_composition():
    for r in (2, 3, 4, 7):
        for i, j in product(range(5), repeat=2):
            p, q = F(i, 4 * r), F(j, 4 * r)
            composed = p + q - r * p * q
            assert 0 <= composed <= F(1, r)
            assert (1 - r * p) * (1 - r * q) == 1 - r * composed
            for a, b in product(range(r), repeat=2):
                marginal = sum(substitution(r, p, a, s) * substitution(r, q, s, b) for s in range(r))
                assert marginal == substitution(r, composed, a, b)


def profile_check():
    # A root with an observed child and an internal child carrying a cherry.
    # The middle edge is split in the raw tree. Its hidden state must be summed.
    r = 3
    for observed in product(range(r), repeat=3):
        x, y, z = observed

        def reduced(params, x=x, y=y, z=z):
            a, b, c, d = params
            return (
                sum(
                    substitution(r, a, s, x)
                    * substitution(r, b, s, t)
                    * substitution(r, c, t, y)
                    * substitution(r, d, t, z)
                    for s, t in product(range(r), repeat=2)
                )
                / r
            )

        def raw(params, x=x, y=y, z=z):
            a, b, c, d, e = params
            return (
                sum(
                    substitution(r, a, s, x)
                    * substitution(r, b, s, h)
                    * substitution(r, e, h, t)
                    * substitution(r, c, t, y)
                    * substitution(r, d, t, z)
                    for s, h, t in product(range(r), repeat=3)
                )
                / r
            )

        def prune(params, x=x, y=y, z=z):
            def tip(a):
                return tuple(F(t == a) for t in range(r))

            def branch(prob, values):
                fidelity = 1 - r * prob
                return tuple(fidelity * v + prob * sum(values) for v in values)

            def fork(left, right):
                return tuple(a * b for a, b in zip(left, right))

            a, b, c, d, e = params
            cherry = fork(branch(c, tip(y)), branch(d, tip(z)))
            root = fork(branch(a, tip(x)), branch(b, branch(e, cherry)))
            return sum(root) / r

        p = min((s != x) + (s != t) + (t != y) + (t != z) for s, t in product(range(r), repeat=2))
        best = F(1, r ** (p + 1))
        assert best == max(reduced(params) for params in product((F(0), F(1, r)), repeat=4))
        for params in product((F(0), F(1, r)), repeat=4):
            assert prune((*params, F(0))) == raw((*params, F(0))) == reduced(params)
        args = (F(1, 9), F(1, 7), F(1, 8), F(1, 4), F(1, 6))
        a, b, c, d, e = args
        assert prune(args) == raw(args) == reduced((a, b + e - r * b * e, c, d)) <= best
        # A multifurcating tree with all leaves adjacent to the root.
        star = min(sum(s != t for t in observed) for s in range(r))
        assert max(
            sum(prod(substitution(r, p, s, t) for p, t in zip(weights, observed)) for s in range(r))
            / r
            for weights in product((F(0), F(1, r)), repeat=3)
        ) == F(1, r ** (star + 1))


def threshold_check():
    for r in range(2, 10):
        for den in range(1, 12):
            for j in range(den + 1):
                u = F(j, den)
                v = 1 - u
                table = {
                    "states": r,
                    "sites": [
                        [
                            {"tree": b, "weight": str(w), "parsimony": p}
                            for b, w, p in zip("AB", (u, v), scores)
                        ]
                        for scores in ((1, 2), (2, 1))
                    ],
                }
                score = F(score_table(table)["profile_likelihood"])
                ratio = r**5 * score
                assert ratio == max(u * u, v * v, r * u * v)
                if 0 < u < 1:
                    assert (ratio < 1) == (r * u * v < 1)
                    assert (ratio == 1) == (r * u * v == 1)
                    if r == 2:
                        assert score < F(1, 32)
    # The site in Bryant et al. has profile 3/32 and favors the costlier tree.
    example = {
        "states": 2,
        "sites": [
            [
                {"tree": "A", "weight": "1/4", "parsimony": 1},
                {"tree": "B", "weight": "3/4", "parsimony": 2},
            ]
        ],
    }
    answer = score_table(example)
    assert answer["profile_likelihood"] == "3/32" and answer["sites"][0]["maximizers"] == ["B"]
    for entry, weight in zip(example["sites"][0], ("1/3", "2/3")):
        entry["weight"] = weight
    assert score_table(example)["sites"][0]["maximizers"] == ["A", "B"]
    for malformed in (True, 0.5, "-1", "7/8"):
        example["sites"][0][0]["weight"] = malformed
        try:
            score_table(example)
        except ValueError:
            pass
        else:
            raise AssertionError("Invalid fixed weight was accepted.")


def check_shared():
    rng = Random(2718)
    for r in (2, 4, 5):
        for d in (1, 2, 3):
            labels = "ABC"[:d]
            for n in range(1, 7):
                sites = [{b: rng.randrange(4) for b in labels} for _ in range(n)]
                scores = {}
                for assignment in product(labels, repeat=n):
                    count = Counter(assignment)
                    fitted = tuple(F(count[t], n) for t in labels)
                    value = prod(
                        F(count[t], n) / r ** (site[t] + 1) for t, site in zip(assignment, sites)
                    )
                    scores[fitted] = max(value, scores.get(fitted, F(0)))
                best = max(scores.values())
                actual = fit_shared(r, sites)
                assert F(actual["profile_likelihood"]) == best
                fits = {tuple(F(e["weights"][t]) for t in labels) for e in actual["fits"]}
                assert fits == {w for w, v in scores.items() if v == best}
                for e in actual["fits"]:
                    assignment = e["assignment"]
                    assert sum(site[t] for t, site in zip(assignment, sites)) == e["mutations"]
                    val = prod(
                        F(e["weights"][t]) / r ** (site[t] + 1) for t, site in zip(assignment, sites)
                    )
                    assert val == best
                    # Re-optimize over assignments for each returned fixed distribution.
                    assert (
                        prod(
                            max(F(e["weights"][t]) / r ** (site[t] + 1) for t in labels)
                            for site in sites
                        )
                        == best
                    )
                    assert sum(F(x) for x in e["weights"].values()) == 1
    sample = [{"A": 1, "B": 2}, {"A": 2, "B": 1}]
    assert len(fit_shared(4, sample)["fits"]) == 3
    assert len(fit_shared(2, sample)["fits"]) == 2
    assert fit_shared(5, sample)["fits"][0]["weights"] == {"A": "1/2", "B": "1/2"}


def check():
    check_composition()
    profile_check()
    threshold_check()
    check_shared()


if __name__ == "__main__":
    check()
    print("Display probabilities, shared weights and reversals passed.")
