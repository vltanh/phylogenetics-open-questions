"""Check the normalized word formula against an independent exact Forward recursion."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod


RHO = F(4, 5)
Q = (F(1, 8), F(7, 8))
R = (F(1, 2), F(1, 2))


def parameters(length, q):
    return length / (length + 2 + q / (1 - q)), F(length, length + 1)


def domain_mass(length):
    if length == 1:
        return F(2, 3)
    if length == 2:
        return F(1, 6)
    return RHO ** (length - 3) / 30


def layouts(length, start=0):
    for left in range(start, length):
        for right in range(left + 1, length + 1):
            yield ((left, right),)
            for suffix in layouts(length, right):
                yield ((left, right),) + suffix


def layout_odds(word, q):
    length = len(word)
    p, r = parameters(length, q)
    gamma = (1 - q) * (1 - p) ** 2 * p**length / ((1 - r) * r**length)
    repeat = q * (1 - p)
    return gamma * sum(
        repeat ** (len(intervals) - 1)
        * prod(
            domain_mass(right - left)
            * prod(Q[a] / (R[a] * p) for a in word[left:right])
            for left, right in intervals
        )
        for intervals in layouts(length)
    )


def generative_mass(length, q, background, emission):
    p, _ = parameters(length, q)

    @cache
    def step(state, i):
        if state in {"left", "join", "right"}:
            if state == "right":
                exit_mass = F(i == length)
            else:
                exit_mass = step("begin", i)
            loop_mass = p * background(i) * step(state, i + 1) if i < length else 0
            return (1 - p) * exit_mass + loop_mass
        if state == "begin":
            return (2 * step("single", i) + step("first", i)) / 3
        if state == "end":
            return (1 - q) * step("right", i) + q * step("join", i)
        if i == length:
            return F(0)
        if state == "first":
            suffix = (step("insert", i + 1) + step("single", i + 1)) / 2
        elif state == "insert":
            suffix = RHO * step("insert", i + 1) + (1 - RHO) * step("single", i + 1)
        else:
            assert state == "single"
            suffix = step("end", i + 1)
        return emission(i) * suffix

    return step("left", 0)


def main():
    assert F(2, 3) + F(1, 6) + F(1, 30) / (1 - RHO) == 1
    square_tilt = tuple(r * (RHO * q / r) ** 2 for q, r in zip(Q, R))
    assert square_tilt == (F(1, 50), F(49, 50))
    assert sum(square_tilt) == 1
    assert F(7, 5) ** 5 > 5
    checked = 0
    for q in (F(0), F(1, 2)):
        for length in range(1, 8):
            _, r = parameters(length, q)
            null_length_mass = (1 - r) * r**length
            null_word_mass = null_length_mass * F(1, 2) ** length
            expected_odds = F(0)
            for word in product(range(2), repeat=length):
                odds = layout_odds(word, q)
                mass = generative_mass(length, q, lambda i: R[word[i]], lambda i: Q[word[i]])
                assert odds * null_word_mass == mass
                expected_odds += F(1, 2) ** length * odds
                checked += 1
            assert expected_odds * null_length_mass == generative_mass(
                length, q, lambda _: F(1), lambda _: F(1)
            )
    print(f"Checked {checked} exact Forward word scores and all associated length masses")


if __name__ == "__main__":
    main()
