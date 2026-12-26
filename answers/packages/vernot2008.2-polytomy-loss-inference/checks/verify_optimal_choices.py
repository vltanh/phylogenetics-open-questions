#!/usr/bin/env python3
"""Independent exhaustive audit of every local minimizing-choice formula.

This compares the literal local cost against the closed characterization,
including tied optima. It does not call the optimized implementation.
The all-size argument is in PolytomyLoss/AllOptimal.lean and the manuscript;
these finite checks are evidence, not a substitute for that argument.
"""

from itertools import product
import json


def subsets(mask):
    current = mask
    while True:
        yield current
        if current == 0:
            break
        current = (current - 1) & mask


def contained(first, second):
    return first & ~second == 0


def main():
    split_cases = 0
    for left, right, incoming in product(range(16), repeat=3):
        surcharge = not contained(incoming, left | right)
        for kept in subsets(incoming):
            for to_left in subsets(kept):
                to_right = kept & ~to_left
                actual = ((kept != incoming) + (not contained(to_left, left))
                          + (not contained(to_right, right)))
                if not surcharge:
                    predicted = (kept == incoming
                                 and contained(incoming & ~right, to_left)
                                 and contained(to_left, left))
                else:
                    predicted = (
                        (kept != incoming and contained(to_left, left)
                         and contained(to_right, right))
                        or (kept == incoming
                            and (contained(incoming & ~right, to_left)
                                 or contained(to_left, left))))
                assert (actual == surcharge) == predicted, (
                    left, right, incoming, kept, to_left, actual, surcharge)
                split_cases += 1

    duplication_cases = 0
    for left, right, need_left, need_right, incoming in product(range(8), repeat=5):
        paid_left = not contained(need_left, left)
        paid_right = not contained(need_right, right)
        absorb_left = 7 if paid_left else left
        absorb_right = 7 if paid_right else right
        absorb = absorb_left & absorb_right
        surcharge = not contained(incoming, absorb)
        for kept in subsets(incoming):
            actual = ((kept != incoming)
                      + (not contained(kept | need_left, left))
                      + (not contained(kept | need_right, right)))
            optimum = paid_left + paid_right + surcharge
            if not surcharge:
                predicted = kept == incoming
            else:
                predicted = (
                    (kept != incoming and contained(kept, absorb))
                    or (kept == incoming
                        and ((not contained(incoming, absorb_left))
                             != (not contained(incoming, absorb_right)))))
            assert (actual == optimum) == predicted, (
                left, right, need_left, need_right, incoming, kept, actual, optimum)
            duplication_cases += 1

    print(json.dumps({"split_choices": split_cases,
                      "duplication_choices": duplication_cases,
                      "all_local_optimal_characterizations": "passed"}, sort_keys=True))


if __name__ == "__main__":
    main()
