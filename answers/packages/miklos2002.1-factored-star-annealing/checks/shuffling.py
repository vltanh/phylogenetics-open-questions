"""Exact rational checks of the factored TKF91 star recursions."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, prod


def bits(k, mask):
    return tuple((mask >> i) & 1 for i in range(k))


def contractions(values, kernels, power, combine=sum, extend=lambda x, y: x * y):
    slices = [list(values)]
    for i, matrix in enumerate(kernels):
        bit = 1 << i
        current = slices[-1]
        slices.append([
            combine(
                extend(current[(mask & ~bit) | (g << i)], matrix[g][bool(mask & bit)] ** power)
                for g in range(2)
            )
            for mask in range(len(current))
        ])
    return slices


def transform(values, kernels, power):
    return contractions(values, kernels, power)[-1]


def best_count(options):
    options = list(options)
    best = max(score for score, _ in options)
    return best, sum(count for score, count in options if score == best)


def include_edge(value, weight):
    score, count = value
    return (score * weight, count) if weight else (F(0), 0)


def add(p, mask):
    return tuple(x + g for x, g in zip(p, bits(len(p), mask)))


class Star:
    """Supplied transition inputs: rho=1/2, pi uniform, q_i=exp(-t_i/2)."""

    def __init__(self, words, times):
        self.words = words
        self.n = tuple(map(len, words))
        self.k = len(words)
        self.size = 1 << self.k
        self.rho = F(1, 2)
        self.a = [(1 - q) / (1 - q / 2) for q in times]
        self.r = [a / 2 for a in self.a]
        self.b = [(1 - q * q - a) * (1 - r) for q, a, r in zip(times, self.a, self.r)]
        self.c = [q * q * (1 - r) for q, r in zip(times, self.r)]
        self.m = [[(1 + q) / 2, (1 - q) / 2] for q in times]
        self.d = 1 / (1 - self.rho * prod(self.a))
        self.start = (1 - self.rho) * prod(1 - r for r in self.r)
        self.u = [((1, b / a), (1, r)) for a, b, r in zip(self.a, self.b, self.r)]
        self.v = [((1, 0), (1, r)) for r in self.r]

    def emissions(self, p, h):
        membership = bits(self.k, h)
        chosen = [i for i in range(self.k) if membership[i]]
        letters = [self.words[i][p[i]] for i in chosen]
        f = sum(
            F(1, 2) * prod(self.m[i][x != z] for i, x in zip(chosen, letters))
            for z in (0, 1)
        )
        b = self.d * self.rho * f * prod(
            c if member else a for a, c, member in zip(self.a, self.c, membership)
        )
        r = self.d * self.rho * prod(
            b if member else a for a, b, member in zip(self.a, self.b, membership)
        )
        return F(1, 2) ** len(chosen), b, r

    def path_weights(self, p=None, previous=None):
        if p is None:
            p = (0,) * self.k
            previous = ("N", self.size - 1)
        if p == self.n:
            yield (), (), self.d
            return
        typ, g = previous
        for h in range(1, self.size):
            dest = add(p, h)
            if any(j > end for j, end in zip(dest, self.n)):
                continue
            pat, b, r = self.emissions(p, h)
            kernel = self.u if typ == "S" else self.v
            v = prod(matrix[gi][hi] for matrix, gi, hi in zip(kernel, bits(self.k, g), bits(self.k, h)))
            options = [("S", "survive", b), ("N", "new", pat * r), ("N", "extend", pat * v)]
            for typ_to, tag, weight in options:
                if weight:
                    for marked, typed, suffix in self.path_weights(dest, (typ_to, h)):
                        yield ((tag, h),) + marked, ((typ_to, h),) + typed, weight * suffix

    def families(self, p=None, immortal=True):
        """Sum directly over each ordered vector of family sizes and survivor flags."""
        if p is None:
            p = (0,) * self.k
        remaining = [n - i for n, i in zip(self.n, p)]
        if not immortal and p == self.n:
            return self.d
        value = F(0)
        for counts in product(*(range(r + 1) for r in remaining)):
            q = tuple(i + l for i, l in zip(p, counts))
            if immortal:
                if q != self.n:
                    suffix = self.families(q, False)
                else:
                    suffix = self.d
                value += prod(
                    (1 - self.r[i]) * (self.r[i] / 2) ** counts[i] for i in range(self.k)
                ) * suffix
                continue
            if not any(counts):
                continue
            for survival in product(*(range(min(l, 1) + 1) for l in counts)):
                branch_factor = F(1)
                for i, (l, s) in enumerate(zip(counts, survival)):
                    if s:
                        branch_factor *= self.c[i] * (self.r[i] / 2) ** (l - 1) if l > 1 else self.c[i]
                    elif l:
                        branch_factor *= self.b[i] * self.r[i] ** (l - 1) / 2 ** l
                    else:
                        branch_factor *= self.a[i]
                letters = F(1)
                if any(survival):
                    letters = sum(
                        F(1, 2) * prod(self.m[i][self.words[i][p[i]] != z] for i, s in enumerate(survival) if s)
                        for z in (0, 1)
                    )
                value += self.d * self.rho * branch_factor * letters * self.families(q, False)
        return (1 - self.rho) * value if immortal else value

    def forward(self, power, projected):
        table = {}

        def entry(p):
            return table.setdefault(p, [[F(0)] * self.size for _ in range(2)])

        entry((0,) * self.k)[1][-1] = self.start ** power
        for p in product(*(range(n + 1) for n in self.n)):
            s, n = entry(p)
            total = sum(s) + sum(n)
            j_values = range(power + 1) if projected else [power]
            u = {j: transform(s, self.u, j) for j in j_values}
            v = {j: transform(n, self.v, j) for j in j_values}
            for h in range(1, self.size):
                dest = add(p, h)
                if any(j > end for j, end in zip(dest, self.n)):
                    continue
                pat, b, r = self.emissions(p, h)
                entry(dest)[0][h] += total * b ** power
                if projected:
                    fresh_and_cont = sum(
                        comb(power, j) * r ** (power - j) * (u[j][h] + v[j][h])
                        for j in j_values
                    )
                else:
                    fresh_and_cont = total * r ** power + u[power][h] + v[power][h]
                entry(dest)[1][h] += pat ** power * fresh_and_cont
        return sum(map(sum, entry(self.n))) * self.d ** power


def direct_transforms():
    for k in range(1, 6):
        masks = range(1 << k)
        for mode in (0, 1):
            kernels = [((1, F(i + 1, 19) if mode else 0), (1, F(i + 1, 11))) for i in range(k)]
            values = [F(i * i + 1, 7) for i in masks]
            for power in range(4):
                result = transform(values, kernels, power)
                for h in masks:
                    direct = sum(
                        values[g] * prod(m[gi][hi] ** power for m, gi, hi in zip(kernels, bits(k, g), bits(k, h)))
                        for g in masks
                    )
                    assert result[h] == direct


def traceback_and_max_counts():
    k = 4
    kernels = [((1, F(0)), (1, F(1, 2)))] * k
    values = [F(1) + (g.bit_count() % 2) for g in range(1 << k)]
    slices = contractions(values, kernels, 2)
    maxima = contractions([(value, g % 3 + 1) for g, value in enumerate(values)],
                          kernels, 1, best_count, include_edge)[-1]
    for destination in range(1 << k):
        products = [
            prod(matrix[g][h] for matrix, g, h in zip(kernels, bits(k, source), bits(k, destination)))
            for source in range(1 << k)
        ]
        maximum = max(value * coefficient for value, coefficient in zip(values, products))
        ties = sum(g % 3 + 1 for g, value in enumerate(values) if value * products[g] == maximum)
        assert maxima[destination] == (maximum, ties)
        for source, coefficient in enumerate(products):
            probability = F(1)
            mask = destination
            for i in reversed(range(k)):
                g = bool(source & (1 << i))
                h = bool(mask & (1 << i))
                previous = (mask & ~(1 << i)) | (g << i)
                numerator = slices[i][previous] * kernels[i][g][h] ** 2
                if not numerator:
                    probability = F(0)
                    break
                probability *= numerator / slices[i + 1][mask]
                mask = previous
            assert probability == values[source] * coefficient ** 2 / slices[-1][destination]


def star_oracles():
    for words, q in [
        ([(0,), (1,)], [F(1, 2), F(3, 4)]),
        ([(1, 0), (), (1,)], [F(4, 5), F(3, 4), F(3, 5)]),
        ([(0, 0), (0, 1), (1,)], [F(3, 5), F(7, 8), F(1, 2)]),
        ([(), ()], [F(1, 5), F(1, 4)]),
    ]:
        star = Star(words, q)
        marked, projected = {}, defaultdict(F)
        for path, typed, suffix in star.path_weights():
            assert path not in marked
            weight = star.start * suffix
            marked[path] = weight
            projected[typed] += weight
        assert star.families() == sum(marked.values())
        for power in (1, 2, 3):
            assert star.forward(power, False) == sum(w ** power for w in marked.values())
            assert star.forward(power, True) == sum(w ** power for w in projected.values())
        if any(projected.values()) and sum(word != () for word in words):
            assert len(marked) >= len(projected)


def warm_example():
    for length in (1, 2):
        star = Star([(0,) * length] * 3, [F(31, 32)] * 3)
        values = list(star.path_weights())
        typed_optimum = (("S", 7),) * length
        optimum = max(weight for _, _, weight in values)
        assert [typed for _, typed, weight in values if weight == optimum] == [typed_optimum]
        pat, b, r = star.emissions((0,) * 3, 7)
        ratio = pat * r / b
        assert 0 < ratio < 1
        for power in (1, 2, 3):
            partition = sum(weight ** power for _, _, weight in values)
            assert optimum ** power / partition <= (1 + ratio ** power) ** -length


if __name__ == "__main__":
    direct_transforms()
    traceback_and_max_counts()
    star_oracles()
    warm_example()
    print("Exact transformed updates, traceback, max counts, family enumeration, typed laws, and warm-mode bounds passed.")
