"""Reproduce the method on synthetic grammars and abstract tree symbols."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path
import json
import sys


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from emissions import prune
from parser import Dual, Grammar, Rule, as_dual


def node_count_distribution(grammar, tracks):
    eps = ("",) * tracks

    @lru_cache(maxsize=None)
    def enumerate_size(state, n):
        out = defaultdict(lambda: F(0))
        if n <= 0:
            return out
        for rule in grammar.rules:
            if rule.parent != state:
                continue
            if len(rule.children) == 0:
                if n == 1:
                    out[tuple(a + b for a, b in zip(rule.left, rule.right, strict=True))] += rule.weight
            elif len(rule.children) == 1:
                sub = enumerate_size(rule.children[0], n - 1)
                for word, weight in sub.items():
                    key = tuple(a + m + b for a, m, b in zip(rule.left, word, rule.right, strict=True))
                    out[key] += rule.weight * weight
            else:
                assert rule.left == rule.right == eps
                for i in range(1, n - 1):
                    l = enumerate_size(rule.children[0], i)
                    r = enumerate_size(rule.children[1], n - 1 - i)
                    for x, u in l.items():
                        for y, v in r.items():
                            out[tuple(a + b for a, b in zip(x, y, strict=True))] += rule.weight * u * v
        return out

    return enumerate_size


def nested_fixture(marker=None):
    e = ("",)
    masses = (F(11, 32),F(1, 8),F(1, 4),F(3, 32),F(1, 16),F(1, 8))
    w = tuple(Dual(x, x) if i == marker else x for i, x in enumerate(masses))
    return Grammar(1, (
        Rule(0, (), e, e, w[0]),
        Rule(0, (0, 0), e, e, w[1]),
        Rule(0, (0,), e, e, w[2]),
        Rule(0, (0,), ("a",), e, w[3]),
        Rule(0, (0,), ("a",), ("b",), w[4]),
        Rule(0, (), ("b",), e, w[5]),
    ))


def endpoint_fixture(origin, deletion, marker=None):
    eps = ("",)
    p = F(3, 5)
    values = {("A",): p * origin * (1 - deletion[0]),
              ("B",): p * (1 - origin) * (1 - deletion[1]),
              eps: p * (origin * deletion[0] + (1 - origin) * deletion[1])}
    if marker is not None:
        origin_class, event = marker
        visible = ("A",) if origin_class == 0 else ("B",)
        origin_mass = origin if origin_class == 0 else 1 - origin
        if event == "lost":
            values[eps] = Dual(values[eps], p * origin_mass * deletion[origin_class])
        else:
            values[visible] = Dual(values[visible], values[visible])
    return Grammar(1, (Rule(0, (), eps, eps, 1 - p),
                       *(Rule(0, (0,), x, eps, w) for x, w in values.items())))


def main():
    tree_emissions = 0
    states = ("", "A", "B")
    birth = {0: {"A": F(2, 3)}, 1: {"B": F(1, 3)}}
    edge = {"": {"": F(1)}, "A": {"": F(1, 4), "B": F(3, 4)},
            "B": {"": F(1, 2), "A": F(1, 2)}}
    for pattern in product(states, repeat=2):
        x, y = pattern
        expected = (F(2, 3) * edge["A"].get(x, 0) * edge["A"].get(y, 0)
                    + F(1, 3) * int(x == "B" and y == ""))
        assert prune((-1, 0, 0), (1, 2), states, "", birth, (None, edge, edge), pattern) == expected
        tree_emissions += 1

    both = ("A", "B")
    missing = ("", "")
    pairs = (missing, both, ("A", ""), ("", "B"))
    kernels = {missing: {missing: F(1)}, both: {x: F(1, 4) for x in pairs},
               ("A", ""): {("A", ""): F(1)}, ("", "B"): {("", "B"): F(1)}}
    for (x,) in product(pairs):
        assert prune((-1, 0), (1,), pairs, missing, {0: {both: F(1)}},
                     (None, kernels), (x,)) == F(1, 4)
        tree_emissions += 1

    # The same raw strings may have several visible alignments.
    null = ("", "")
    raw = Grammar(1, (Rule(0, (), null, null, F(3, 8)),
                      Rule(0, (0,), null, null, F(1, 4)),
                      *(Rule(0, (0,), x, null, F(1, 8)) for x in
                        (("a", "b"), ("a", ""), ("", "b")))))
    families = 0
    for a, b in product(range(4), repeat=2):
        words = ("a" * a, "b" * b)
        fixed_tracks = raw.likelihood(words, right_linear=True)
        general_chart = raw.likelihood(words)
        assert fixed_tracks == general_chart
        if a == b == 1:
            assert fixed_tracks == F(1, 9)
        families += 1

    nested = nested_fixture()
    root = (F(1, 2),)
    assert nested.nullable_map(root) == root
    qlo, qhi = nested.nullable_bounds(8)
    assert qlo[0] <= root[0] <= qhi[0] and qhi[0] - qlo[0] <= F(1, 2)**8
    expansions = node_count_distribution(nested, 1)
    cumulative = defaultdict(F)
    for nodes in range(1, 10):
        for obs, prob in expansions(0, nodes).items():
            cumulative[obs] += prob
    parsed = 0
    for n in range(5):
        for word in product("ab", repeat=n):
            words = ("".join(word),)
            exact = nested.likelihood(words, nullable=root)
            lo = nested.likelihood(words, nullable=qlo)
            hi = nested.likelihood(words, nullable=qhi)
            assert 0 <= cumulative[words] <= exact <= hi
            assert lo <= exact
            parsed += 1
    marked = nested_fixture(marker=1)
    marked_nullable = marked.nullable_with_derivative(root)
    assert marked_nullable == (Dual(F(1, 2), F(1, 20)),)
    direct = node_count_distribution(marked, 1)
    calls = 0
    for obs in (("",), ("a",), ("b",), ("ab",), ("aab",)):
        deriv = as_dual(marked.likelihood(obs, nullable=marked_nullable))
        truncated = as_dual(sum(direct(0, i)[obs] for i in range(1, 10)))
        assert truncated.slope <= deriv.slope
        assert deriv.value == nested.likelihood(obs, nullable=root)
        calls += 1

    # Bernoulli EM updates based on including the fully invisible events.
    origin = F(1, 3)
    deletion = (F(2, 5), F(1, 4))
    words = ("AB", "A", "ABB", "BA", "BBA")
    scalar = endpoint_fixture(origin, deletion)
    old = F(1)
    counts = defaultdict(F)
    p = F(3, 5)
    h = p * (origin * deletion[0] + (1 - origin) * deletion[1])
    for word in words:
        weight = scalar.likelihood((word,), right_linear=True)
        old *= weight
        for cls, event in product((0, 1), ("lost", "kept")):
            marked = endpoint_fixture(origin, deletion, (cls, event))
            dual = as_dual(marked.likelihood((word,), right_linear=True))
            assert dual.value == weight
            expected = (len(word) + 1) * p * (origin if cls == 0 else 1 - origin) * deletion[cls] / (1 - h)
            if event == "kept":
                expected = word.count("A" if cls == 0 else "B")
            assert dual.slope / weight == expected
            counts[cls, event] += expected

    n = tuple(counts[cls, "lost"] + counts[cls, "kept"] for cls in (0, 1))
    new_origin = n[0] / sum(n)
    new_d = tuple(counts[cls, "lost"] / n[cls] for cls in (0, 1))
    new = endpoint_fixture(new_origin, new_d)
    improved = F(1)
    for word in words:
        improved *= new.likelihood((word,), right_linear=True)
    assert improved > old
    print(json.dumps({"gap_extended_tree_emissions": tree_emissions,
                      "multitrack_linear_vs_general": families,
                      "nested_parse_certificates": parsed,
                      "nested_marker_checks": calls,
                      "event_count_identities": len(words) * 4,
                      "em_likelihood_ratio": float(improved / old)}, indent=2))


def verify_falsey_terminal():
    empty = ("",)
    grammar = Grammar(1, (Rule(0, (), (0,), empty, F(1)),))
    assert grammar.likelihood(((0,),)) == 1
    assert grammar.likelihood(((0,),), right_linear=True) == 1
    assert grammar.likelihood(((),)) == 0
    invisible = Grammar(1, (Rule(0, (), (), (), F(1)),))
    assert invisible.likelihood(()) == 1


if __name__ == "__main__":
    verify_falsey_terminal()
    main()
