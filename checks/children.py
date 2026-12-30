"""Check the finite equations for the parent split distribution with a common child law."""

from math import comb

import sympy as sp


x, y, z = sp.symbols("x y z")
u = sp.Symbol("u")


def comparisons(moment, second, prime=None):
    """Build child marginals and independent parent rows in the ground field."""
    def reduce(value):
        if prime is None:
            return sp.factor(value)
        num, den = sp.cancel(value).as_numer_denom()
        # Verify the divisions used in the row calculation in the residue field.
        return sp.Poly(num * pow(int(den), -1, prime), x, y, z, modulus=prime).as_expr()

    def coefficient(row, i, j):
        return row[min(i, j), max(i, j)]

    def child(i, j):
        return coefficient(q, i, j)

    def parent(i, j):
        return coefficient(v, i, j)

    q = {(1, 1): sp.S.One, (2, 2): moment, (3, 3): second}
    for n in range(3, 8):
        for i in reversed(range(1, (n-1)//2 + 1)):
            j = n-i
            if j == i+1:
                q[i, j] = reduce(child(i, i)/2)
            else:
                q[i, j] = reduce(child(i, j-1)-child(i+1, j-1))

    scale = {n: reduce(sum(child(1, j) for j in range(1, n))) for n in range(2, 8)}

    def split(i, j):
        return reduce(child(i, j)/scale[i+j])

    rate = [sp.S.One]
    for i in range(1, 6):
        rate.append(reduce(sum(comb(i, h)*split(h+2, i-h)*rate[h] for h in range(i))))

    v = {(1, 1): sp.S.One}
    b = sp.Symbol("b")
    for n in range(3, 9):
        row = [None, b]
        k = n//2
        for i in range(1, k):
            j = n-1-i
            row.append(parent(i, j)-row[i]-b*split(i, j))
        if n % 2:
            test = 2*row[k]+b*split(k, k)-parent(k, k)
        else:
            test = row[k]-{4: x, 6: y, 8: z}[n]
        start = reduce(-test.subs(b, 0)/sp.diff(test, b))
        for i in range(1, k+1):
            v[i, n-i] = reduce(row[i].subs(b, start))

    def joint(i, j):
        return (parent(i+2, j)*rate[i] + parent(i, j+2)*rate[j] +
                parent(2, i+j)*split(i, j))

    def test(i, j):
        return reduce(joint(i, j)*parent(1, i+j-1)-joint(1, i+j-1)*parent(i, j))

    return tuple(test(*ij) for ij in [(2, 2), (2, 3), (2, 4), (3, 3)])


def classical():
    data = [
        (sp.S.Zero, sp.S.Zero, x*(15*x-1)*(35*x+13)/126000),
        (sp.Rational(1, 8), sp.Rational(3, 128), (12*x-1)*(15*x-1)*(60*x+7)/2837835),
        (sp.Rational(1, 5), sp.Rational(3, 70), (9*x-1)**2*(45*x-1)/1088640),
    ]
    for first, second, expected in data:
        a, b, _, _ = comparisons(first, second)
        assert sp.expand(sp.resultant(a, b, y)-expected) == 0
        if first == sp.Rational(1, 5):
            assert sp.solve(a.subs(x, sp.Rational(1, 45)), y) == [-sp.S.One/75]


def exceptional():
    prime = 37
    cubic = 10*u**3 - 15*u**2 + 8*u - 1
    assert sp.Poly(cubic, u).is_irreducible
    assert cubic.subs(u, 27) % prime == 0
    assert (175*27**2+22*27-3-176*29) % prime == 0
    a, b, f, g = comparisons(sp.Integer(27), sp.Integer(29), prime)
    assert a == 16*x**2+16*x*y-18*x+17*y-4
    assert b == -5*x**2-7*x*y-11*x-4*y-8
    assert f == -11*x**2+9*x*y+15*x*z+5*x-7*y**2-13*y-3*z+1
    assert g == 8*x**2-11*x*y-15*x*z+11*x-18*y**2-3*y*z-17*y-5*z+11

    def mod(value):
        return sp.Poly(value, x, y, z, modulus=prime).as_expr()

    def det(c, d, t):
        return mod(sp.diff(c, t)*d.subs(t, 0)-sp.diff(d, t)*c.subs(t, 0))

    e, h = det(a, b, y), det(f, g, z)
    k = mod(sum(h.coeff(y, i)*(-a.subs(y, 0))**i*sp.diff(a, y)**(3-i) for i in range(4)))
    assert e == -5*x**3+10*x**2-8*x-4
    assert k == -5*x**6+5*x**5+x**4+17*x**3-15*x**2-18*x+1
    for remainder in [15*x**2-16*x+9, 8-14*x, 4]:
        k, e = e, sp.rem(k, e, x, modulus=prime)
        assert e == remainder


if __name__ == "__main__":
    classical()
    exceptional()
    print("Parent quartets and the cubic obstruction verified.")
