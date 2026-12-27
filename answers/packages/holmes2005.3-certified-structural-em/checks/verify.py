"""Rational NNI certificate and independent checks of the rate calculation."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import product

from certificate import lower_gain
from rates import bridge, endpoint_at, stationary_m_step
from tkf import edge_parameters, endpoint_kernel, FiniteTree, space


def verify_nni():
    rho = F(1, 8)
    composition = {'A': F(1, 2), 'C': F(1, 2)}
    def full_prior(x):
        return (1-rho)*rho**len(x)*F(1, 2)**len(x)

    support = {0: ('A',), 1: ('A',), 2: ('C',), 3: ('C',),
               4: space(composition, 4), 5: space(composition, 4)}
    old = ((0, 4), (1, 5), (2, 4), (3, 5), (4, 5))
    bases = (F(99, 100), F(4, 5), F(4, 5), F(99, 100), F(4, 5))
    edges = {e: edge_parameters(rho, b) for e, b in zip(old, bases)}
    def residue_kernel(base):
        return {(x, y): (1 + base if x == y else 1 - base) / 2
                for x, y in product(composition, repeat=2)}

    records = {e: (endpoint_kernel(a, b, c, composition, residue_kernel(base)), b, c)
               for (e, (a, b, c, _)), base in zip(edges.items(), bases)}
    tree = FiniteTree(support, {e: a[0] for e, a in records.items()}, full_prior)
    remove = {(5, 1): records[1, 5], (4, 2): records[2, 4]}
    add = {(4, 1): records[1, 5], (5, 2): records[2, 4]}

    def length_kernel(a, b, c):
        single = endpoint_kernel(a, b, c, {'A': 1}, {('A', 'A'): 1})
        return lambda m, n: single('A'*m, 'A'*n)

    length_records = {e: length_kernel(a, b, c) for e, (a, b, c, _) in edges.items()}

    def length_tree(cutoff):
        return FiniteTree({**{a: (1,) for a in range(4)}, 4: tuple(range(cutoff+1)),
                           5: tuple(range(cutoff+1))}, length_records, lambda n: (1-rho)*rho**n)

    inner, outer = {4: 4, 5: 4}, {4: 12, 5: 12}
    decay = {e: p[3] for e, p in edges.items()}
    score, tail = lower_gain(tree, add, remove, inner, rho, decay, F(1, 2),
                             (length_tree(4), length_tree(12), outer))
    assert score > F(216, 10**7) and 0 < tail < F(2, 10**9)
    print(f"Certified NNI [finite score lower bound {float(score):.8g}, omitted loss at most {float(tail):.8g}].")

    # Independent explicit central endpoint sum for an old nonedge joint.
    old_center = tree.paired(4, 5)
    expected = sum(
        full_prior(x) * records[4, 5][0](x, y) * records[0, 4][0](x, 'A') *
        records[2, 4][0](x, 'C') * records[1, 5][0](y, 'A') * records[3, 5][0](y, 'C')
        for x, y in product(support[4], support[5])
    )
    assert expected == sum(old_center.values()) == sum(tree.paired(1, 4).values())
    # The midpoint pair transition is reversible on the whole word states.
    midpoint = records[4, 5][0]
    for x, y in product(space(composition, 2), repeat=2):
        assert full_prior(x) * midpoint(x, y) == full_prior(y) * midpoint(y, x)


    # Recompute the endpoint posterior on the new topology before proposing rates.
    good = ((4, 0), (4, 1), (5, 2), (5, 3), (4, 5))
    good_old = {c: e for c, e in zip(good, old)}
    good_records = {e: records[prev] for e, prev in good_old.items()}
    good_length_records = {tuple(sorted(e)): length_records[prev] for e, prev in good_old.items()}
    fresh = FiniteTree(support, {tuple(sorted(e)): a[0] for e, a in good_records.items()}, full_prior)
    def length_after(cutoff):
        spaces = {**{a: (1,) for a in range(4)}, 4: tuple(range(cutoff+1)), 5: tuple(range(cutoff+1))}
        return FiniteTree(spaces, good_length_records, lambda n: (1-rho)*rho**n)

    def dec(x):
        return D(x.numerator) / D(x.denominator)

    with localcontext() as ctx:
        ctx.prec = 40
        root = fresh.marginal(4)
        norm = sum(root.values())
        root_length = dec(sum(len(w) * mass for w, mass in root.items()) / norm)
        total = [D(0)] * 3
        total_time = D(0)
        comp = {x: dec(f) for x, f in composition.items()}
        for edge, base in zip(good, bases):
            time = -7*dec(base).ln()
            total_time += time
            trans = {pair: dec(value) for pair, value in residue_kernel(base).items()}
            for (x, y), weight in fresh.paired(*edge).items():
                bridge_stats = bridge(time, D(1)/7, D(8)/7, x, y, comp, trans)
                total = [a + dec(weight/norm)*b for a, b in zip(total, bridge_stats)]
        new_lam, new_mu = stationary_m_step(root_length, D(1), *total, total_time)
        # Rational exponent-grid proposal, followed by the exact structural acceptance test.
        l, m = round(7*new_lam), round(7*new_mu)
        assert (l, m) == (2, 3)

    candidate = {}
    for edge, base in zip(good, bases):
        new_ratio = F(l, m)
        d = (1-base**(m-l))/(1-new_ratio*base**(m-l))
        b = new_ratio*d
        candidate[edge] = (endpoint_kernel(base**m, b, d, composition, residue_kernel(base)), b, d)

    def new_prior(x):
        return (1-new_ratio)*new_ratio**len(x)*F(1, 2)**len(x)

    new_decay = {tuple(sorted(e)): decay[other] for e, other in good_old.items()}
    rate_score, rate_tail = lower_gain(
        fresh, candidate, good_records, inner, rho, new_decay, F(1, 2),
        (length_after(4), length_after(12), outer),
        (4, full_prior, new_prior, new_ratio)
    )
    assert rate_score > F(18, 10**5) and 0 < rate_tail < F(15, 10**9)
    print(f"Certified subsequent quartet rate move [score {float(rate_score):.8g}, omitted loss {float(rate_tail):.8g}].")


def verify_rates():
    with localcontext() as ctx:
        ctx.prec = 58
        lam, mu, t = D('0.32'), D('0.78'), D('1.3')
        pi = {'A': D('0.5'), 'C': D('0.5')}
        unchanged = {(a, b): int(a == b) for a, b in product(pi, repeat=2)}
        births, deaths, z = bridge(t, lam, mu, '', '', pi, unchanged)
        assert abs(births - deaths) < D('1e-52')

        def masses(time):
            rho = lam / mu
            p = ((lam - mu) * time).exp()
            d = (1-p)/(1-rho*p)
            return rho*d, d

        def integrand(s):
            b1, _ = masses(s)
            b2, d2 = masses(t-s)
            x = b1*d2
            return (1-b1)*(1-b2)*x / (1-x)**2 / (1-masses(t)[0])

        # Empty-endpoint bridge exposure by independent Simpson integration.
        intervals = 512
        step = t / intervals
        approx = integrand(D(0)) + integrand(t)
        approx += sum((4 if j % 2 else 2) * integrand(step*j) for j in range(1, intervals))
        assert abs(step * approx / 3 - z) < D('1e-10')

        source, target = 'AC', 'AAC'
        births, deaths, z = bridge(t, lam, mu, source, target, pi, unchanged)
        assert abs(births-deaths-1) < D('1e-52')
        expected = (D(len(source)), D(1), births, deaths, z, t)
        new_lam, new_mu = stationary_m_step(*expected)

        def complete_score(l, m):
            ratio = l / m
            return len(source)*ratio.ln() + (1-ratio).ln() + births*l.ln() + deaths*m.ln() - (z+t)*l-z*m

        def observed(l, m):
            ratio = l / m
            prior = (1-ratio)*ratio**len(source)*D('0.5')**len(source)
            return prior * endpoint_at(t, l, m, pi, unchanged)(source, target)

        assert complete_score(new_lam, new_mu) > complete_score(lam, mu)
        assert observed(new_lam, new_mu) > observed(lam, mu)
        print("Verified stationary rate update and bridge exposure independently.")


if __name__ == '__main__':
    verify_nni()
    verify_rates()
