#!/usr/bin/env python3
"""Check the index arithmetic and saved observations from the paired EPA-ng runs."""
from decimal import Decimal
from fractions import Fraction
import json
from pathlib import Path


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


if __name__ == "__main__":
    index_and_compensation()
    checks = Path(__file__).parent
    check_observations(json.loads((checks / "observations.json").read_text()))
    print("Index arithmetic, compensation bounds and saved run comparisons passed.")
