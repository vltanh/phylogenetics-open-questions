"""Exact, independent checks; no Lean compilation is performed.

The large-n certificates use integer arithmetic only. The exponential input
family is not enumerated and no particular large obstruction is claimed to
have been found: the proved counting certificate establishes its existence.
"""
from fractions import Fraction
from functools import cache
from itertools import product
from pathlib import Path
import json


def agreement(x, y):
    return sum(a == b for a, b in zip(x, y))


def encode(t):
    if t[0] == 'L':
        return [('L', t[1])]
    return [('J', t[1])] + encode(t[2]) + encode(t[3])


def decode(tokens):
    stack = []
    for kind, label in reversed(tokens):
        if kind == 'L':
            stack.append(('L', label))
        else:
            left, right = stack.pop(), stack.pop()
            stack.append(('J', label, left, right))
    assert len(stack) == 1
    return stack[0]


@cache
def expressions(alphabet, leaves):
    if leaves == 1:
        return tuple(('L', a) for a in range(alphabet))
    return tuple(('J', s, l, r)
                 for k in range(1, leaves)
                 for s in (False, True)
                 for l in expressions(alphabet, k)
                 for r in expressions(alphabet, leaves - k))


def exact_certificate(n, numerator, denominator, k):
    """M(a+2)^N < 3^N a^k after clearing rational denominators."""
    N = n * (n - 1) // 2
    assert numerator > denominator > 0 and 0 <= k <= N
    M = (n + 2) ** (2 * n - 1)
    left = M * (numerator + 2 * denominator) ** N
    right = 3 ** N * numerator ** k * denominator ** (N - k)
    assert left < right
    bit_gap = right.bit_length() - left.bit_length()
    # Since left < 2^L and right >= 2^(R-1), failure < 2^(1-bit_gap).
    return dict(taxa=n, pairs=N, a=f'{numerator}/{denominator}',
                forbidden_agreement=k, maximum_agreement=k - 1,
                ratio_upper_bound=str(Fraction(k - 1, N)),
                failure_probability_strictly_below_power_of_two=1 - bit_gap,
                integer_inequality_verified=True)


def verify():
    moments = 0
    for N in range(8):
        y = tuple(i % 3 for i in range(N))
        for a in (Fraction(3, 2), Fraction(2), Fraction(5, 3)):
            total = sum((a ** agreement(x, y) for x in product(range(3), repeat=N)), Fraction())
            assert total == (a + 2) ** N
            moments += 1
    prefix_checks = 0
    for n in range(1, 5):
        seen = set()
        for t in expressions(n, n):
            tokens = encode(t)
            assert len(tokens) == 2 * n - 1
            assert decode(tokens) == t
            assert tuple(tokens) not in seen
            seen.add(tuple(tokens))
            prefix_checks += 1
        assert len(seen) <= (n + 2) ** (2 * n - 1)
    # Exhaustively verify the bad-word inequality for several finite families.
    families_checked = 0
    for N in range(1, 7):
        candidates = [tuple((i + shift) % 3 for i in range(N)) for shift in range(3)]
        candidates += [tuple(0 for _ in range(N))]
        words = list(product(range(3), repeat=N))
        for a in (Fraction(3, 2), Fraction(2)):
            for k in range(N + 2):
                bad = sum(any(agreement(x, y) >= k for y in candidates) for x in words)
                assert bad * a ** k <= len(candidates) * (a + 2) ** N
                families_checked += 1
    certs = []
    for n, q, a in ((500, Fraction(49,100), Fraction(98,51)),
                    (1000, Fraction(9,20), Fraction(18,11)),
                    (2000, Fraction(21,50), Fraction(42,29))):
        N = n * (n - 1) // 2
        k = (q.numerator * N + q.denominator - 1) // q.denominator
        certs.append(exact_certificate(n, a.numerator, a.denominator, k))
        print(certs[-1], flush=True)
    return dict(moment_identities=moments, prefix_round_trips=prefix_checks,
                bad_word_bounds=families_checked, finite_certificates=certs,
                lean_compiled=False, status='all exact checks passed')


if __name__ == '__main__':
    result = verify()
    Path(__file__).with_name('verification.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))
