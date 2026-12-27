"""Check the two-match and padded optimal-path laws with exact arithmetic."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod


R = (F(1, 4), F(1, 4), F(1, 2))
T = (F(7, 5), F(1, 5), F(1))
RHO = sum(r * t for r, t in zip(R, T))
Q = tuple(r * t / RHO for r, t in zip(R, T))
Q0 = (F(3, 8), F(1, 8), F(1, 2))


def parameters(length, q):
    q = F(q)
    if type(length) is not int or length < 1 or q not in (0, F(1, 2)):
        raise ValueError("a positive target length and q of zero or one half are required")
    return length / (length + 2 + q / (1 - q)), F(length, length + 1)


def validate_word(word, n):
    word = tuple(word)
    if not word or any(type(a) is not int or not 0 <= a < len(R) for a in word):
        raise ValueError("a nonempty sequence of ternary letter indices is required")
    if type(n) is not int or n < 1:
        raise ValueError("query length must be a positive integer")
    return word


def layout_max(word, q, n, informative):
    word = validate_word(word, n)
    q = F(q)
    length = len(word)
    p, r = parameters(length, q)
    fragment_weight = F(2, n * (n + 1))
    gamma = (1 - q) * (1 - p) ** 2 * p**length / ((1 - r) * r**length)
    c = q * (1 - p)

    @cache
    def domain(i, j):
        width = j - i
        best = F(0)
        for start in range(n):
            for end in range(start, n):
                optional = tuple(range(max(2, start + 1), end + 1)) if informative else ()
                for choices in product((0, 1), repeat=len(optional)):
                    k = width - (end - start + 1) - sum(choices)
                    if k < 0:
                        continue
                    if start == 0 and end >= 1:
                        route = F(1, 2) if k == 0 else (1 - RHO) * RHO ** (k - 1) / 2
                    elif k == 0:
                        route = F(1)
                    else:
                        continue
                    biased = prod(Q[a] / R[a] for a in word[i + 1:i + 1 + k])
                    padded = F(1)
                    for m in range(start, end + 1):
                        offset = m - start + k * (m >= 1)
                        offset += sum(bit for at, bit in zip(optional, choices) if at <= m)
                        a = word[i + offset]
                        if m < 2:
                            biased *= Q[a] / R[a]
                        elif informative:
                            padded *= Q0[a] / R[a]
                    best = max(
                        best,
                        fragment_weight * route * biased * padded / (p**width * 2**len(optional)),
                    )
        return best

    @cache
    def place(start):
        return max(
            (
                domain(i, j) * max(F(1), c * place(j))
                for i in range(start, length)
                for j in range(i + 1, length + 1)
            ),
            default=F(0),
        )

    one = max(domain(i, j) for i in range(length) for j in range(i + 1, length + 1))
    result = place(0)
    if c * one <= 1:
        assert result == one
    return gamma * result


def generative_max(word, q, n, informative):
    word = validate_word(word, n)
    q = F(q)
    length = len(word)
    p, r = parameters(length, q)
    fragment_weight = F(2, n * (n + 1))

    @cache
    def flank(kind, i):
        stop = F(i == length) if kind == "suffix" else begin(i)
        loop = p * R[word[i]] * flank(kind, i + 1) if i < length else F(0)
        return max((1 - p) * stop, loop)

    @cache
    def begin(i):
        return fragment_weight * max(
            match(start, end, i)
            for start in range(n)
            for end in range(start, n)
        )

    @cache
    def match(position, end, i):
        if i == length:
            return F(0)
        law = Q if position < 2 else (Q0 if informative else R)
        if position == end:
            continuation = max((1 - q) * flank("suffix", i + 1), q * flank("join", i + 1))
        elif position == 0:
            continuation = max(match(1, end, i + 1), insert(end, i + 1)) / 2
        elif informative:
            direct = match(position + 1, end, i + 1)
            through_insert = (
                R[word[i + 1]] * match(position + 1, end, i + 2)
                if i + 1 < length
                else F(0)
            )
            continuation = max(direct, through_insert) / 2
        else:
            continuation = match(position + 1, end, i + 1)
        return law[word[i]] * continuation

    @cache
    def insert(end, i):
        if i == length:
            return F(0)
        return Q[word[i]] * max(
            RHO * insert(end, i + 1), (1 - RHO) * match(1, end, i + 1)
        )

    null_word = (1 - r) * r**length * prod(R[a] for a in word)
    return flank("prefix", 0) / null_word


def background_domain(word, n, rho):
    # Score starts with a match and can skip one background letter
    # between successive matches. The uniform fragment weight cancels.
    word = validate_word(word, n)
    rho = F(rho)
    if not 0 < rho <= 1:
        raise ValueError("the direct transition probability must lie in (0, 1]")
    match_odds = tuple(t / rho for t in T)
    width = len(word)

    @cache
    def continuation(i, matches_left):
        if i == width - 1:
            return F(1)
        if matches_left == 0:
            return F(0)
        direct = rho * match_odds[word[i + 1]] * continuation(i + 1, matches_left - 1)
        inserted = F(0)
        if i + 2 < width:
            inserted = (
                (1 - rho) * match_odds[word[i + 2]] * continuation(i + 2, matches_left - 1)
            )
        return max(direct, inserted)

    return match_odds[word[0]] * continuation(0, n - 1)


def check_background_inserts():
    b = min(T)
    delta = b / (2 * (1 + b))
    background = (delta / 2, delta / 2, 1 - delta)
    rho = sum(r * t for r, t in zip(background, T))
    assert sum(r * t**2 for r, t in zip(background, T)) == 1
    assert (1 - rho) / rho < b
    checked = 0
    for length in range(1, 7):
        for word in product(range(len(T)), repeat=length):
            all_match = prod(T[a] for a in word) / rho
            assert background_domain(word, length, rho) == all_match
            assert background_domain(word, max(1, length - 1), rho) <= all_match
            checked += 2
    return checked


def main():
    assert parameters(3, 0) == (F(3, 5), F(3, 4))
    assert all(isinstance(p, F) for p in parameters(3, 0))
    assert layout_max(iter((0, 1, 2)), "1/2", 2, False) == generative_max((0, 1, 2), F(1, 2), 2, False)
    assert RHO == F(9, 10)
    assert Q == (F(7, 18), F(1, 18), F(5, 9))
    assert sum(Q) == sum(Q0) == 1
    assert max(q / r for q, r in zip(Q0, R)) == F(3, 2)
    assert sum(r * t**2 for r, t in zip(R, T)) == 1
    checked = 0
    for q in (F(0), F(1, 2)):
        for n, informative in ((2, False), (4, False), (4, True)):
            for length in range(1, 6):
                for word in product(range(len(R)), repeat=length):
                    assert layout_max(word, q, n, informative) == generative_max(
                        word, q, n, informative
                    )
                    checked += 1
    print(f"Checked {checked} optimal scores across targets, hit modes and query profiles")
    print(f"Checked {check_background_inserts()} domain bounds with background-only insertions")


if __name__ == "__main__":
    main()
