#!/usr/bin/env python3
"""Check the index arithmetic and saved observations from the paired EPA-ng runs."""
from decimal import Decimal
from fractions import Fraction
from collections import Counter
from itertools import chain, combinations, product
from tempfile import TemporaryDirectory
import re
import sys
import json
from pathlib import Path

from generate import generate


def index_and_compensation():
    for rates in (1, 2, 4, 8):
        values = list(range(32 * rates))
        for start in range(17):
            shift = start * rates
            assert shift + (-start) * rates == 0
            view = values[shift:]
            for site in range(8):
                for rate in range(rates):
                    correct = values[(start + site) * rates + rate]
                    assert correct == view[site * rates + rate]
                    observed = values[start + site * rates + rate]
                    assert correct - observed == (rates - 1) * start
                    assert (correct == observed) == (rates == 1 or start == 0)
    scale = Fraction(2**256, 1)
    true = [Fraction(1, 32), Fraction(1, 8), Fraction(1, 16), Fraction(3, 8)]
    counters = [8, 2, 4, 5]
    for error in ([-2, -2, -2, -2], [-3, -1, 0, 3]):
        recovered = sum(
            (value * scale**counter) * scale**(-(counter + bias))
            for value, counter, bias in zip(true, counters, error)
        )
        ratio = recovered / sum(true)
        assert ratio == sum(value * scale**-bias for value, bias in zip(true, error)) / sum(true)
        assert scale**-max(error) <= ratio <= scale**-min(error)

    for cap in (0, 1, 4, 12):
        def effective(cs):
            return [min(c, min(cs) + cap) for c in cs]

        def capped(cs):
            return sum(
                value * scale**(counter - eff)
                for value, counter, eff in zip(true, counters, effective(cs))
            )

        for offsets in product((-2, 0, 3), repeat=len(counters)):
            shifted = [c + delta for c, delta in zip(counters, offsets)]
            lo, hi = min(offsets), max(offsets)
            assert all(lo <= b - a <= hi for a, b in zip(effective(counters), effective(shifted)))
            assert scale**(-hi) <= capped(shifted) / capped(counters) <= scale**(-lo)


def check_observations(observations):
    synthetic = observations["synthetic"]

    def result(source, mode, n, shape):
        return synthetic[f"{source}-{mode}-{n}-{shape}"]

    for source in ("stock", "stride", "bundled"):
        for n in (2000, 2001):
            single = result(source, "auto", n, "q2")
            batch = result(source, "auto", n, "batch")
            assert single["edge"] == single["target_edge"]
            if n == 2000 or source == "stride":
                assert single == batch
            else:
                assert single["edge"] != batch["edge"]
                assert Decimal(batch["score"]) - Decimal(single["score"]) > 40000

    for n in (2000, 2001):
        with_scalers = result("stock", "on", n, "batch")
        without_scalers = result("stock", "off", n, "batch")
        assert without_scalers == result("stock", "off", n, "q2")
        assert with_scalers["edge"] != with_scalers["target_edge"]
        assert without_scalers["edge"] == without_scalers["target_edge"]
    assert result("stock", "auto", 2001, "batch") == result("stock", "on", 2001, "batch")
    assert result("stock", "auto", 2001, "q2") == result("stride", "auto", 2001, "batch")

    public = observations["public_example"]
    before = public["stock-batch"]
    after = public["fixed-batch"]
    assert before.keys() == after.keys()
    assert len(before) == 12
    assert sum(before[q]["edge"] != after[q]["edge"] for q in before) == 6
    assert before["L126660"]["edge"] != after["L126660"]["edge"]
    assert after["L126660"]["edge"] == public["fixed-singleton"]["L126660"]["edge"]
    assert public["fixed-singleton"] == public["stock-singleton"]

    for key, row in observations["control"].items():
        assert row == observations["control"][key.replace("batch", "q1")]
    for n in (2000, 2001):
        for mode in ("auto", "on", "off"):
            assert result("stride", mode, n, "batch") == result("stock", mode, n, "q2")
        for shape in ("batch", "q2"):
            assert result("bundled", "auto", n, shape) == result("stock", "auto", n, shape)
    assert result("stock", "auto", 2001, "batch")["weight"] == "1.000000000000"
    complete = observations["complete"]
    original = complete["stock-batch"]
    corrected = complete["fixed-batch"]
    single = complete["stock-singleton"]
    assert single == complete["fixed-singleton"]
    assert original.keys() == corrected.keys() == single.keys()
    assert len(single) == 100
    assert sum(original[q]["edge"] != single[q]["edge"] for q in single) == 49
    assert all(corrected[q]["edge"] == single[q]["edge"] for q in single)
    assert all(corrected[q]["score"] != single[q]["score"] for q in single)
    assert (before["L126660"]["edge"], original["L126660"]["edge"],
            single["L126660"]["edge"]) == (4038, 4040, 4039)


    assert sum(original[q]["edge"] != single[q]["edge"] and
               Decimal(original[q]["weight"]) == 1 for q in single) == 27

def check_cherries(observations):
    """Bound the ideal likelihood using only equal-length sibling pairs."""
    for n, mode, totals in [(2000, "on", (11538, 3504)), (2001, "auto", (11497, 3478))]:
        with TemporaryDirectory() as path:
            work = Path(path)
            generate(n, work)
            tree = (work / "tree.nwk").read_text()
            pairs = re.findall(r"\((t\d+):0\.12,(t\d+):0\.12\)", tree)
            assert len(set(chain.from_iterable(pairs))) == 2 * len(pairs)
            lines = (work / "reference.fasta").read_text().splitlines()
            ref = {a[1:]: b for a, b in zip(lines[::2], lines[1::2], strict=True)}
            assert len(ref) == n and all(len(s) == 40 and set(s) <= set("ACGT") for s in ref.values())
            first, last = (work / "batch.fasta").read_text().splitlines()[1::2]
            assert first == ref["t0"][:20] + "-" * 20
            assert last == "-" * 20 + ref[f"t{n // 2}"][20:]

        mismatches = rare = bits = 0
        for i in range(20, 40):
            freq = Counter(tuple(sorted((ref[a][i], ref[b][i]))) for a, b in pairs)
            counts = sorted(freq[x] for x in combinations("ACGT", 2))
            d, k = sum(counts), sum(counts[:2])
            assert k >= 1
            assert k == min(sum(freq[x] for x in pair)
                            for pair in combinations(list(combinations("ACGT", 2)), 2))
            mismatches += d
            rare += k
            bits += 2 * (d - 1) + k - 1
        assert (mismatches, rare) == totals
        assert bits >= 26412
        upper = -bits * Decimal(2).ln()
        stock = Decimal(observations["synthetic"][f"stock-{mode}-{n}-batch"]["score"])
        stride = Decimal(observations["synthetic"][f"stride-{mode}-{n}-batch"]["score"])
        assert stock >= -17103 and stock > upper + 1200
        assert stride <= upper
        print(n, "ideal log score at most", upper, "stock", stock, "stride", stride)


def check_errors(held):
    expected = {"2000": (53, 53, 0, 0), "2001": (162, 53, 35, 7), "5000": (147, 34, 37, 3)}
    for n, totals in expected.items():
        assert held[n]["backbone_fn"] == 0
        queries = held[n]["queries"]
        assert queries.keys() == held["2000"]["queries"].keys() and len(queries) == 64
        if n == "2001":
            assert all(queries[q]["stride"]["delta"] == held["2000"]["queries"][q]["stride"]["delta"]
                       for q in queries)
        if n == "2000":
            assert all(p["stock"] == p["stride"] for p in queries.values())
        pairs = [(p["stock"]["delta"], p["stride"]["delta"]) for p in queries.values()]
        assert all(a >= 0 and b >= 0 for a, b in pairs)
        assert (sum(a for a, b in pairs), sum(b for a, b in pairs),
                sum(b < a for a, b in pairs), sum(b > a for a, b in pairs)) == totals


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python with assertions enabled")
    index_and_compensation()
    checks = Path(__file__).parent
    saved = json.loads((checks / "observations.json").read_text())
    check_observations(saved)
    check_cherries(saved)
    check_errors(json.loads((checks / "heldout.json").read_text()))
    if len(sys.argv) > 1:
        paired = json.loads(Path(sys.argv[1]).read_text())
        assert set(paired) == {"synthetic", "public_example", "complete", "control"}
        for group, rows in paired.items():
            assert rows == saved[group], group
    print("Arithmetic, saved placements and paired delta error tables passed.")
