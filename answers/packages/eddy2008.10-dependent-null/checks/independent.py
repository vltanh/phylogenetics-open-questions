"""Exact synthetic checks with path enumeration and incomplete null support."""

from collections import Counter
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from calibrate import Automaton, calibrate, local_profile, switching_null

ALPHABET = "xyz"


def explicit_paths(machine, word):
    """Sum scalar path weights without a matrix product or suffix recursion."""
    states = range(len(machine.initial))
    weights = []
    for trace in product(states, repeat=len(word) + 1):
        value = machine.initial[trace[0]] * machine.terminal[trace[-1]]
        for t, symbol in enumerate(word):
            value *= machine.matrices[symbol][trace[t]][trace[t + 1]]
        weights.append(value)
    return sum(weights)


def test_null_zeros_and_adaptive_budgets():
    H = Automaton([1, 0], [1, 1], {"x": [[1, 1], [0, 0]], "y": [[1, 0], [1, 0]],
                                   "z": [[0, 1], [1, 0]]})
    R = Automaton([1, 0], [1, 1], {"x": [[0, 1], [0, 1]], "y": [[1, 0], [0, 0]],
                                   "z": [[0, 0], [1, 0]]})
    words = ["".join(word) for word in product(ALPHABET, repeat=4)]
    Hs = {word: explicit_paths(H, word) for word in words}
    Rs = {word: explicit_paths(R, word) for word in words}
    hsum, rsum = sum(Hs.values()), sum(Rs.values())
    live = [word for word in words if Rs[word] > 0]
    assert len(live) < len(words)
    assert any(Hs[word] > 0 for word in words if Rs[word] == 0)
    scores = {word: Hs[word] / Rs[word] for word in live}
    assert len(set(scores.values())) < len(scores)
    upper = {}
    expectation = 0
    for word in live:
        exact_tail = sum(Rs[v] for v in live if scores[v] >= scores[word]) / rsum
        evidence = scores[word] * rsum / hsum
        exact = calibrate(word, 0, H, R, tight=True, e_value=True, unconditioned=True)
        assert exact.lower == exact.upper == exact_tail
        assert exact.e_value == evidence
        expectation += Rs[word] / rsum * evidence
        # Choose a per-word budget from a previous certificate on that same word.
        preliminary = calibrate(word, 0, H, R, budget=1, unconditioned=True)
        adaptive = 3 if preliminary.upper >= Fraction(1, 2) else 0
        certificate = calibrate(word, 0, H, R, budget=adaptive,
                                tight=True, e_value=True, unconditioned=True)
        assert certificate.lower <= exact_tail <= certificate.upper
        assert certificate.evaluated <= adaptive
        upper[word] = certificate.upper
    assert 0 < expectation < 1
    for level in upper.values():
        assert sum(Rs[word] for word in live if upper[word] <= level) <= level * rsum
    zero = next(word for word in words if Rs[word] == 0)
    try:
        calibrate(zero, 0, H, R, unconditioned=True)
    except ValueError:
        pass
    else:
        raise AssertionError("The observed word must be in the null support")


def test_regime_paths():
    q = Fraction
    initial = (q(1, 2), q(1, 2))
    moves = ((q(19, 20), q(1, 20)), (q(1, 10), q(9, 10)))
    composition = ({"x": q(3, 4), "y": q(1, 4)}, {"x": q(1, 4), "y": q(3, 4)})
    copying = (q(1, 5), q(2, 5))
    machine = switching_null(initial, moves, composition, copying)

    def latent_law(word):
        mass = 0
        for regimes in product(range(2), repeat=len(word)):
            state = regimes[0]
            probability = initial[state] * composition[state][word[0]]
            for t in range(1, len(word)):
                before, state = regimes[t - 1], regimes[t]
                emit = (1 - copying[state]) * composition[state][word[t]]
                if word[t - 1] == word[t]:
                    emit += copying[state]
                probability *= moves[before][state] * emit
            mass += probability
        return mass

    assert all(machine.score(word) == latent_law(word)
               for letters in product("xy", repeat=5) for word in ["".join(letters)])
    assert latent_law("xxyxy") == q(49473621, 5120000000)
    assert latent_law("xyxxy") == q(50344089, 5120000000)


def test_type_mixtures():
    q = Fraction
    kernels = (
        {"xx": (q(1,3),q(1,3),q(1,3)), "yy": (q(1,2),q(1,2),0)},
        {"xx": (q(1,2),q(1,4),q(1,4)), "yy": (0,q(1,3),q(2,3))},
    )

    def type_of(word):
        return word[:2], frozenset(Counter(zip(word, word[1:], word[2:])).items())

    def probability(word, model):
        value = q(1, 9)
        for i in range(2, len(word)):
            transition = model.get(word[i-2:i], (q(1,3),)*3)
            value *= transition[ALPHABET.index(word[i])]
        return value

    mixture_by_type = {}
    for chars in product(ALPHABET, repeat=6):
        word = "".join(chars)
        mixed = (probability(word, kernels[0]) + 2 * probability(word, kernels[1])) / 3
        kind = type_of(word)
        assert mixture_by_type.setdefault(kind, mixed) == mixed


def test_case_sensitive_automata():
    assert local_profile("X", "XXY").score("X") == local_profile("X", "XY").score("X")
    with TemporaryDirectory() as directory:
        path = Path(directory, "machine.json")
        path.write_text(json.dumps({
            "initial": [1], "terminal": [1], "matrices": {"x": [[3]], "X": [[1]]},
        }))
        run = subprocess.run([sys.executable, str(Path(__file__).with_name("calibrate.py")),
                              "x", "--unconditioned", "--alternative", str(path)],
                             check=True, capture_output=True, text=True)
        result = json.loads(run.stdout)
        assert result["p_lower"] == result["p_upper"] == "1/2"


if __name__ == "__main__":
    test_null_zeros_and_adaptive_budgets()
    test_regime_paths()
    test_type_mixtures()
    test_case_sensitive_automata()
    print("Explicit state paths, null zeros, score ties, adaptive budgets and case-sensitive input passed.")
