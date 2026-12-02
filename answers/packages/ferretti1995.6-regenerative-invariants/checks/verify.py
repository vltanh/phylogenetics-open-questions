"""Exact checks of occupation-score moments, a singular-gradient example and boundary handling."""

from fractions import Fraction as Q
from itertools import product

from regen import analyze, cycle_groups, return_cycles


def stationary_pair(first, second):
    return second / (first + second), first / (first + second)


def cycle_moments(first, second):
    # N(0)=1 and N(1) is zero or a shifted geometric with success second.
    return first / second, first * (2 - second) / second**2


def verify_moments():
    probabilities = [Q(n, 6) for n in range(1, 7)]
    checked = 0
    for first, second in product(probabilities, repeat=2):
        p0, p1 = stationary_pair(first, second)
        mean_count, second_count = cycle_moments(first, second)
        assert mean_count == p1 / p0
        # Compare the expected occupation from the renewal balance equations.
        assert (1 - first) + mean_count * second == 1
        assert first + mean_count * (1 - second) == mean_count
        assert 1 + mean_count == 1 / p0
        for degree in range(1, 5):
            for word in product((0, 1), repeat=degree):
                # Product across different cycles. A term with r copies of 1
                # uses r distinct cycle counts; the rest contribute one.
                count_ones = sum(word)
                expected_product = mean_count**count_ones
                assert expected_product == p0**(degree - count_ones) * p1**count_ones / p0**degree
                expected_square = second_count**count_ones
                assert expected_square >= expected_product**2
                checked += 1
    return checked


def verify_example():
    first, second = Q(1, 4), Q(1, 2)
    p0, p1 = stationary_pair(first, second)
    mean_count, second_count = cycle_moments(first, second)
    assert (p0, p1) == (Q(2, 3), Q(1, 3))
    assert (mean_count, second_count) == (Q(1, 2), Q(3, 2))
    mean_score = (1 - 2 * mean_count)**2
    variance = (1 - 4 * mean_count + 4 * second_count)**2 - mean_score**2
    assert (mean_score, variance) == (0, 25)
    transitions = ((1 - first, first), (second, 1 - second))
    plug_in = sum((p0, p1)[a] * transitions[a][b] *
                  (1 - Q(a + b, 2) - 2 * Q(a + b, 2))**2
                  for a, b in product((0, 1), repeat=2))
    assert plug_in == Q(5, 4)
    # Direct observed path with cycles with K = 0, 1, 2, 3, plus discarded endpoints.
    data = "1001011011101"
    cycles = list(return_cycles(data, "0"))
    assert [count["1"] for count, _ in cycles] == [0, 1, 2, 3]
    assert [length for _, length in cycles] == [1, 2, 3, 4]
    direct = [(Q(1), "00"), (Q(-4), "01"), (Q(4), "11")]
    # Ordered nonsymmetric expansion has group scores of 1*1 - 4*1*1 + 0
    # and 1*1 - 4*1*3 + 4*2*3. A symmetrized word table matches factor products.
    assert list(cycle_groups(data, "0", 2, direct)) == [(-3, 2), (13, 12)]
    symmetric = [(Q(1), "00"), (Q(-2), "01"), (Q(-2), "10"), (Q(4), "11")]
    assert list(cycle_groups(data, "0", 2, symmetric)) == [(-1, 2), (15, 12)]
    assert analyze(data, "0", 2, symmetric, 2)[0] == 1
    assert analyze(data, "0", 2, symmetric, 3) is None
    # Padding short monomials matches expanding in the same factor order.
    short = [(Q(1), ""), (Q(-6), "1"), (Q(9), "11")]
    expanded = [(Q(1), "00"), (Q(1), "01"), (Q(-5), "10"), (Q(4), "11")]
    short_groups = list(cycle_groups(data, "0", 2, short))
    assert short_groups == list(cycle_groups(data, "0", 2, expanded)) == [(2, 2), (18, 12)]
    assert list(return_cycles("1110", "0")) == []
    assert list(return_cycles("11", "0")) == []


if __name__ == "__main__":
    print(f"{verify_moments()} exact stationary moments matched on two-state chains.")
    verify_example()
    print("Singular-gradient, fixed-horizon and homogenization checks passed.")
