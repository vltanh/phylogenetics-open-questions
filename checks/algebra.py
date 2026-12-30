"""Reconstruct the finite rigidity calculations from sampling equations."""

from math import comb

import sympy as sp

u, z = sp.symbols("u z")


def row_system(inside, fixed):
    """Solve for the symmetric table through size seven by deleting a singleton."""
    values = {(1, 1): sp.S.One, (2, 2): u, fixed: z}
    for n in range(3, 8):
        row = [(i, n-i) for i in range(1, n//2 + 1)]
        free = [k for k in row if k not in values]
        unknowns = sp.symbols(f"r0:{len(free)}")
        values.update(zip(free, unknowns))
        get = lambda i, j: values[tuple(sorted((i, j)))]
        system = [get(i, n-1-i) - inside(get, 1, i, n-1-i) for i in range(1, (n-1)//2 + 1)]
        solution, = sp.solve(system, unknowns, dict=True)
        for k in free:
            values[k] = sp.factor(values[k].subs(solution))

    def cross(i, j):
        r = i + j - 1
        return sp.factor(inside(get, 2, i, j)*get(1, r) - inside(get, 2, 1, r)*get(i, j))

    return cross(2, 2), cross(2, 3)


def check_root():
    def insert(f, c, i, j):
        return (2*i-1)*f(i+c, j) + (2*j-1)*f(i, j+c) + f(c, i+j)

    a, b = row_system(insert, (1, 5))
    a, b = sp.expand(2520*a), sp.expand(436590*b)
    assert a == 45*u**2 + 10080*u*z - 142*u - 11760*z + 21
    assert b == 765*u**2 + 90720*u*z - 573*u - 39312*z + 70
    assert sp.expand(sp.resultant(a, b, z) - 336*(12*u - 1)*(15*u - 1)*(60*u + 7)) == 0


def check_yule():
    def insert(f, c, i, j):
        def rate(k):
            return sp.S.One if c == 1 else sp.Rational(2, 3*(k+1))
        return (f(i+c, j)*rate(i) + f(i, j+c)*rate(j) +
                f(c, i+j)*sp.Rational(2, (i+j-1)*comb(i+j, i)))

    a, b = row_system(insert, (3, 3))
    a, b = sp.expand(-1512*a), sp.expand(-100800*b)
    assert a == 162*u**2 - 180*u*z - 99*u + 220*z + 5
    assert b == 5265*u**2 - 9000*u*z - 2322*u + 5000*z + 113
    assert sp.expand(sp.resultant(a, b, z) - 140*(9*u - 1)**2*(45*u - 1)) == 0


def check_bicomb():
    # Marginalize the symmetric root sizes after deleting a uniform leaf.
    x, a = sp.symbols("x a")
    b = {4: x}
    side = {(4, 2): 2*x}
    for n in range(5, 8):
        vals = {i: sp.Symbol(f"u{n}_{min(i, n-i)}") for i in range(2, n-1)}
        system = [n*side[n-1, i] - (i+1)*vals[i+1] - (n-i)*vals[i]
                  for i in range(2, n-2)]
        if n == 6:
            system.append(vals[2] - a)
        sol, = sp.solve(system, list(set(vals.values())), dict=True)
        side.update({(n, i): sol[v] for i, v in vals.items()})
        b[n] = sum(sol[v] for v in vals.values())/2
        assert sp.expand(n*(b[n]-b[n-1])-2*side[n, 2]) == 0
    d, e = [sp.expand(2*b[n] - side[n, 2] - side[n, 3] - (1+b[n])*b[n-2]) for n in (6, 7)]
    assert sp.expand(28*(3-5*x)*d - 30*(3-x)*e - x*(5*x-1)*(35*x+39)) == 0
    example = {x: sp.Rational(3, 25), a: sp.Rational(3, 20)}
    assert d.subs(example) == 0 and e.subs(example) == sp.Rational(3, 125)


if __name__ == "__main__":
    check_root()
    check_yule()
    check_bicomb()
    print("Root weights, Yule child probabilities and bicomb residuals verified.")
