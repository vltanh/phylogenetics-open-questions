"""Check affine local odds by matched coordinate chains and rational fixtures."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from pathlib import Path
from random import Random
from subprocess import run
from sys import executable
from tempfile import TemporaryDirectory

from local_odds import (
    Affine,
    GeometricOdds,
    conditioned_normalizer,
    joint_conditioned_normalizer,
    read_background,
    sequence_weight,
)


def chain_weights(x, y, odds, gap, theta, multiple):
    """Enumerate strictly increasing match coordinates, then place core boundaries."""
    yield Q(1)
    for k in range(1, min(len(x), len(y)) + 1):
        for rows in combinations(range(len(x)), k):
            for columns in combinations(range(len(y)), k):
                match_product = prod(odds[x[i], y[j]] for i, j in zip(rows, columns))
                gaps = [
                    (i2 - i1 - 1, j2 - j1 - 1)
                    for i1, i2, j1, j2 in zip(rows, rows[1:], columns, columns[1:])
                ]
                boundaries = product([False, True], repeat=k - 1) if multiple else [(False,) * (k - 1)]
                for cut in boundaries:
                    factor = theta ** (1 + sum(cut))
                    for (a, b), split in zip(gaps, cut):
                        if split:
                            continue
                        if a and b and not gap.ordered:
                            factor = 0
                            break
                        if a:
                            factor *= gap.open_x * gap.ext_x ** (a - 1)
                        if b:
                            factor *= gap.open_y * gap.ext_y ** (b - 1)
                    if factor:
                        yield match_product * factor


def check_finite():
    rng = Random(21405)
    alphabet_x = "XW"
    alphabet_y = "JKL"
    px = {"X": Q(3, 8), "W": Q(5, 8)}
    py = {"J": Q(1, 6), "K": Q(2, 6), "L": Q(3, 6)}
    for case in range(80):
        x = rng.choices(alphabet_x, k=rng.randrange(7))
        y = rng.choices(alphabet_y, k=rng.randrange(7))
        odds = {(a, b): Q(rng.randrange(1, 9), rng.randrange(1, 7))
                for a, b in product(alphabet_x, alphabet_y)}
        gap = Affine(Q(2, 3), Q(7, 6), Q(3, 5), Q(5, 4), bool(case % 2))
        theta = Q(rng.randrange(1, 5), rng.randrange(1, 7))
        for multiple in [False, True]:
            weights = list(chain_weights(x, y, odds, gap, theta, multiple))
            assert sequence_weight(x, y, odds, gap, theta, multiple) == sum(weights)
            assert sequence_weight(x, y, odds, gap, theta, multiple, True) == max(weights)
            if case < 12:
                x = x[:3]
                n = len(y[:3])
                finite_x = {
                    query: sum(prod(py[b] for b in target)
                               * sum(chain_weights(query, target, odds, gap, theta, multiple))
                               for target in product(alphabet_y, repeat=n))
                    for query in product(alphabet_x, repeat=len(x))
                }
                assert conditioned_normalizer(x, n, py, odds, gap, theta, multiple) == finite_x[tuple(x)]
                assert joint_conditioned_normalizer(len(x), n, px, py, odds, gap, theta, multiple) == sum(
                    prod(px[a] for a in query) * z for query, z in finite_x.items()
                )


def check_cutoffs():
    p = {"X": Q(1)}
    q = {"Y": Q(1)}
    theta = Q(1, 4)
    gaps = Affine(Q(1), Q(1), Q(1), Q(1))
    lengths = (Q(1, 2), Q(1, 2))
    assert GeometricOdds(p, q, *lengths, {("X", "Y"): Q(1)}, gaps, theta, False).normalizer == 2
    for match, gap, multiple, cause in (
        (Q(1), gaps, True, "multiple hits"),
        (Q(4, 3), gaps, False, "Core score"),
        (Q(1), Affine(Q(1), Q(2), Q(1), Q(1)), False, "gap-run"),
    ):
        try:
            GeometricOdds(p, q, *lengths, {("X", "Y"): match}, gap, theta, multiple)
        except ValueError as error:
            assert cause in str(error)
        else:
            raise AssertionError(f"Equality at the {cause} cutoff should diverge")


def check_exact_json():
    scratch = Path.home() / ".local" / "state" / "agent-scratch"
    scratch.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix="affine-odds-", dir=scratch) as directory:
        path = Path(directory) / "background.json"
        tail = Q(1, 10**25)
        path.write_text('{"X": 0.9999999999999999999999999, "Y": 1e-25}')
        assert read_background(path) == {"X": 1 - tail, "Y": tail}
        cli = Path(__file__).with_name("local_odds.py")
        result = run([executable, cli, "XY", "YX", "--background", path],
                     text=True, capture_output=True)
        assert result.returncode == 0, result.stderr
        for invalid in ('[]', '{"X": true}', '{"X": "1/0"}', '{"X": 0.9}'):
            path.write_text(invalid)
            result = run([executable, cli, "X", "X", "--background", path],
                         text=True, capture_output=True)
            assert result.returncode == 2 and "Traceback" not in result.stderr


if __name__ == "__main__":
    check_finite()
    check_cutoffs()
    check_exact_json()
    print("PASS: coordinate-chain alignment, fixed-length expectations, strict cutoffs and exact JSON")
