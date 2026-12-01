"""An integer certificate for the order-15 average radius-two ball recurrence."""
from fractions import Fraction
from tail import transfer, tail_counts


def multiply(p, q):
    product = [0]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            product[i+j] += a*b
    return product


def denominator(q):
    result = [1]
    for factor in [[1, -q]]*5 + [[1, -1]]*5 + [[1, 1]] + [[1, 1, 1]]*2:
        result = multiply(result, factor)
    return result


def numerator(q):
    scores = list(tail_counts(transfer(q, 2), 14))
    c = denominator(q)
    return [sum(c[j]*scores[i-j] for j in range(i+1)) for i in range(15)]


def recurrence_certificate(q):
    rows = transfer(q, 2)
    f = [[1]*len(rows)]
    for _ in range(15):
        f.append([sum(w*f[-1][j] for j, w in row) for row in rows])
    c = denominator(q)
    assert all(sum(c[i]*f[15-i][s] for i in range(16)) == 0 for s in range(len(rows)))
    return len(rows)


def check_leading(q):
    x = Fraction(1, q)
    other = (1-x)**5*(1+x)*(1+x+x*x)**2
    lead = sum(a*x**j for j, a in enumerate(numerator(q))) / (24*other)
    assert lead == Fraction((q-1)**4, 4*q*q)


def fast_count(q, n):
    """Binary powering modulo the monic degree-15 recurrence polynomial."""
    if n < 0 or q < 1:
        raise ValueError("invalid length or alphabet")
    initial = list(tail_counts(transfer(q, 2), 14))
    c = denominator(q)
    def compose(a, b):
        p = multiply(a, b)
        for j in range(len(p)-1, 14, -1):
            for i in range(1, 16):
                p[j-i] -= p[j]*c[i]
        return p[:15]
    result, power = [1], [0, 1]
    while n:
        if n % 2:
            result = compose(result, power)
        power = compose(power, power)
        n //= 2
    return sum(a*b for a, b in zip(result, initial))


if __name__ == "__main__":
    sizes = [recurrence_certificate(q) for q in range(1, 37)]
    print("All state recurrence identities passed for q=1,...,36; stable graph has", sizes[-1], "states.")
    for q in range(2, 31):
        check_leading(q)
    print("Leading coefficient polynomial identity verified at 29 distinct integers.")
    for q in (1, 2, 3, 4, 14):
        counts = list(tail_counts(transfer(q, 2), 200))
        for n in (0, 1, 14, 15, 16, 23, 55, 200):
            assert fast_count(q, n) == counts[n]
    print("Forty binary-powering checks passed.")
