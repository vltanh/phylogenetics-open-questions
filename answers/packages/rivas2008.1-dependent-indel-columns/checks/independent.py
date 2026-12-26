"""Replay scalar first-passage laws for visible patterns and hidden runs."""

from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from likelihood import GAP, ColumnModel, TreeColumns


def singleton_edge(sampled, gamma, persistence, p):
    tree = TreeColumns(
        (-1, 0), sampled, ((F(1),),) * 2, (((F(1),),),) * 2, (F(0), gamma), (1,)
    )
    return ColumnModel(tree, (0,), p, (F(0),), ((),), (persistence,))


def check_erased_words():
    cases = 0
    for gamma, persistence, p in product(
        (F(0), F(1, 3), F(1)),
        (F(0), F(3, 4), F(63, 64)),
        (F(1, 5), F(13, 16)),
    ):
        model = singleton_edge((1,), gamma, persistence, p)
        visible = 1 - gamma
        hidden_to_hidden = 1 - (1 - persistence) * visible
        visible_to_hidden = (1 - persistence) * gamma
        hidden_to_visible = (1 - persistence) * visible
        visible_to_visible = 1 - visible_to_hidden
        for cap in (None, 0, 1, 3):
            hidden_run = p * hidden_to_hidden
            run_sum = (1 / (1 - hidden_run) if cap is None else
                       sum((hidden_run**h for h in range(cap)), F(0)))
            first = p * visible + p**2 * gamma * hidden_to_visible * run_sum
            transition = p * visible_to_visible + p**2 * visible_to_hidden * hidden_to_visible * run_sum
            last = (1 - p) * (1 + p * visible_to_hidden * run_sum)
            zero = (1 - p) + p * gamma * (1 - p) * run_sum
            assert model.likelihood((), cap)[0] == zero
            for n in range(1, 6):
                assert model.likelihood(((0,),) * n, cap)[0] == first * transition ** (n - 1) * last
                cases += 1
    return cases


def check_all_hidden():
    p = F(3, 5)
    model = singleton_edge((), F(1, 3), F(4, 5), p)
    assert model.likelihood(()) == (1, None)
    for cap in range(5):
        assert model.likelihood((), cap) == (1 - p ** (cap + 1), p ** (cap + 1))
    assert model.likelihood(((),)) == (0, None)
    assert model.likelihood(((),), 4) == (0, 0)
    observed = singleton_edge((1,), F(1, 3), F(4, 5), p)
    assert observed.likelihood(((0,), (GAP,))) == (0, None)
    assert observed.likelihood(((0,), (GAP,)), 0) == (0, 0)
    try:
        observed.likelihood((), -1)
    except ValueError:
        return
    raise AssertionError("negative truncation accepted")


if __name__ == "__main__":
    erased = check_erased_words()
    check_all_hidden()
    print(json.dumps({"scalar_first_passage_words": erased, "all_hidden_and_invalid_words": True}, indent=2))
