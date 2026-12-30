"""Exact checks of branch propagation, projections, mechanism laws and continuous priors."""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, prod

from discordance import dirichlet_moment, intersection, species_triple, tv


@cache
def tips(tree):
    if isinstance(tree, str):
        return frozenset(tree)
    return tips(tree[0]) | tips(tree[1])


def forest(*trees):
    return tuple(sorted(trees, key=lambda t: min(tips(t))))


def prune(tree, keep):
    """Induce the tree on retained tips and suppress unary vertices."""
    if isinstance(tree, str):
        return tree if tree in keep else None
    children = tuple(t for child in tree if (t := prune(child, keep)) is not None)
    return forest(*children) if len(children) == 2 else next(iter(children), None)


def transfer(tree, donor, recipient):
    """A sampled recipient carries a copy of the donor's allele."""
    def join(t):
        if isinstance(t, str):
            return forest(donor, recipient) if t == donor else t
        return forest(*(join(child) for child in t))
    return join(prune(tree, tips(tree) - {recipient}))


def duplication(first, second, keep):
    """Join independently sampled ancestral copies after reciprocal loss."""
    return forest(prune(first, keep), prune(second, tips(second) - keep))


def push(law, fn):
    out = defaultdict(F)
    for tree, weight in law.items():
        out[fn(tree)] += weight
    return out


@cache
def merges(state):
    return tuple(forest(forest(state[i], state[j]),
                        *(t for k, t in enumerate(state) if k not in (i, j)))
                 for i, j in combinations(range(len(state)), 2))


@cache
def layers(state):
    """Positive coefficients indexed by the number of virtual rings."""
    count = comb(len(state), 2)
    layer = {state: F(1)}
    sequence = [layer]
    for i in range(count, 0, -1):
        next_layer = defaultdict(F)
        for current, weight in layer.items():
            successors = merges(current)
            assert len(successors) <= i
            if i > len(successors):
                next_layer[current] += weight * F(i - len(successors), i)
            for target in successors:
                next_layer[target] += weight / i
        assert sum(next_layer.values()) == 1 and min(next_layer.values()) > 0
        sequence.append(next_layer)
        layer = next_layer
    assert all(len(z) == 1 for z in layer)
    return sequence


@cache
def signed(state):
    """First-pair conditioning, integrated term by term in the power basis."""
    rate = len(merges(state))
    out = defaultdict(F, {(state, rate): F(1)})
    for successor in merges(state):
        for (target, power), weight in signed(successor).items():
            assert power < rate
            out[target, power] += weight / (rate - power)
            out[target, rate] -= weight / (rate - power)
    return {key: w for key, w in out.items() if w}


def check_branch():
    for j in range(1, 6):
        initial = tuple("abcde"[:j])
        terms = defaultdict(F)
        count = comb(j, 2)
        for k, layer in enumerate(layers(initial)):
            for end, weight in layer.items():
                for r in range(k + 1):
                    terms[end, count - k + r] += weight * comb(count, k) * comb(k, r) * (-1) ** r
        assert {key: w for key, w in terms.items() if w} == signed(initial)
    print("PASS branch coefficients against first-pair conditioning")


def edges(species):
    """Internal clades below the root, in postorder."""
    if isinstance(species, str):
        return ()
    return tuple(c for child in species if not isinstance(child, str)
                 for c in (*edges(child), tips(child)))


def paths(species):
    """Yield topology, beta exponents and weight for each species-tree traversal."""
    def traverse(tree, root):
        if isinstance(tree, str):
            yield (tree,), (), F(1)
            return
        for left, right in product(*(traverse(child, False) for child in tree)):
            merged = forest(*left[0], *right[0])
            base = left[1] + right[1]
            factor = left[2] * right[2]
            sequence = layers(merged)
            if root:
                for end, mass in sequence[-1].items():
                    yield end, base, factor * mass
                continue
            count = len(sequence) - 1
            for k, layer in enumerate(sequence):
                for end, mass in layer.items():
                    yield end, base + ((count - k, k),), factor * comb(count, k) * mass

    for (gene,), powers, weight in traverse(species, True):
        yield gene, powers, weight


def evaluate(species, x):
    out = defaultdict(F)
    for gene, powers, weight in paths(species):
        out[gene] += weight * prod(z ** u * (1 - z) ** v
                                 for z, (u, v) in zip(x, powers, strict=True))
    assert sum(out.values()) == 1 and min(out.values()) >= 0
    return out


def direct(species, x):
    """Signed expansion through clade transitions, independently of the layers."""
    table = dict(zip(edges(species), x, strict=True))

    def traverse(tree):
        if isinstance(tree, str):
            return {(tree,): F(1)}
        result = defaultdict(F)
        survival = table.get(tips(tree), F(0))
        for (l, a), (r, b) in product(*(traverse(child).items() for child in tree)):
            for (end, power), coefficient in signed(forest(*l, *r)).items():
                result[end] += a * b * coefficient * survival ** power
        return result

    result = traverse(species)
    assert all(len(z) == 1 or not mass for z, mass in result.items())
    return {z[0]: mass for z, mass in result.items() if len(z) == 1}


def outgroup(tree, subset):
    children = prune(tree, subset)
    return next(t for t in children if isinstance(t, str))


def check_projections():
    u = F(1, 2)
    first, second = (("a", "b"), "c"), (("a", "c"), "b")
    for rest in (None, "d", ("d", "e")):
        pair = tuple((t, rest) if rest else t for t in (first, second))
        laws = []
        for species in pair:
            clades = edges(species)
            x = tuple(u if not i else F(1, i + 2) for i in range(len(clades)))
            law = evaluate(species, x)
            assert law == direct(species, x)
            laws.append(law)
            for subset in combinations(sorted(tips(species)), 3):
                group = outgroup(species, subset)
                sisters = set(subset) - {group}
                survival = prod(z for z, c in zip(x, clades)
                                if sisters <= c and group not in c)
                projected = push(law, lambda gene: outgroup(gene, subset))
                expected = species_triple(subset.index(group), survival)
                assert tuple(projected[j] for j in subset) == expected
        p, q = (tuple(law[t] for t in laws[0]) for law in laws)
        assert tv(p, q) == 1 - u
        threshold = (1 - u) / (2 - u)
        assert intersection(p, q, threshold) is not None
        assert intersection(p, q, threshold - F(1, 10000)) is None
        for candidate in (p, q):
            # A uniform replacement channel with an unbiased signed inverse.
            error = F(1, 9)
            contrast = tuple(int(r > s) - int(r < s) for r, s in zip(p, q))
            average = F(sum(contrast), len(contrast))
            inverse = tuple((value - error * average) / (1 - error) for value in contrast)
            noisy = tuple((1 - error) * pi + error / len(candidate) for pi in candidate)
            assert sum(v * pi for v, pi in zip(inverse, noisy)) == sum(
                c * pi for c, pi in zip(contrast, candidate))
    print("PASS topology projections, common-component threshold and channel inversion")


AB = (("a", "b"), ("c", "d"))
AC = (("a", "c"), ("b", "d"))
AD = (("a", "d"), ("b", "c"))
OBS = (AB, AB, AC, AD)
MAX_RATE = F(1, 5)
SHAPES = ((2, 2), (2, 2), (1, 2), (2, 1))
ZERO = ((0, 0),) * len(SHAPES)


def plus(powers, increments):
    return tuple((a + c, b + d) for (a, b), (c, d) in zip(powers, increments, strict=True))


def mechanism_laws(p):
    transferred = push(p, lambda tree: transfer(tree, "a", "c"))
    lost = defaultdict(F)
    for (first, a), (second, b) in product(p.items(), repeat=2):
        lost[duplication(first, second, {"a", "d"})] += a * b
    assert sum(transferred.values()) == sum(lost.values()) == 1
    return transferred, lost


def check_mechanisms():
    p = evaluate(AB, (F(1, 2), F(1, 2)))
    h, d = mechanism_laws(p)
    assert d == {AD: 1}
    assert all({"a", "c"} in edges(tree) for tree in h)
    # A nonzero minor witnesses identification at this fixed clean candidate.
    assert ((h[AC] - p[AC]) * (d[AD] - p[AD]) != (d[AC] - p[AC]) * (h[AD] - p[AD]))
    triple = evaluate((("a", "b"), "c"), (F(1, 2),))
    assert push(triple, lambda t: transfer(t, "a", "c")) == push(
        triple, lambda t: transfer(t, "c", "a"))
    print("PASS transfer and loss kernels, fixed-candidate rank and direction aliasing")


def alternatives(species, observed):
    """Latent choices for a single observation and balanced candidate."""
    for gene, powers, weight in paths(species):
        if gene == observed:
            # 1 - rho Y = (1 - rho) + rho (1 - Y).
            yield "clean", powers + ((0, 0), (0, 0)), weight * (1 - MAX_RATE)
            yield "clean", powers + ((0, 1), (0, 0)), weight * MAX_RATE
        if transfer(gene, "a", "c") == observed:
            yield "transfer", powers + ((1, 0), (1, 0)), weight * MAX_RATE
    # The retained blocks each have size two, so their induced subtrees are fixed.
    if observed == AD:
        yield "loss", ZERO[:2] + ((1, 0), (0, 1)), MAX_RATE


def evidence(species, mark=None):
    states = {ZERO: F(1)}
    for i, observation in enumerate(OBS):
        result = defaultdict(F)
        for mechanism, inc, mass in alternatives(species, observation):
            if i == mark and mechanism == "clean":
                continue
            for d, w in states.items():
                result[plus(d, inc)] += mass * w
        states = result
    return sum(w * prod(dirichlet_moment(ab, uv) for ab, uv in zip(SHAPES, d))
               for d, w in states.items())


@cache
def quadrature(shape, degree):
    """Integrate the Lagrange basis exactly against a beta density."""
    nodes = tuple(F(i, degree) for i in range(degree + 1))
    out = []
    for x in nodes:
        a = [F(1)]
        for y in nodes:
            if y == x:
                continue
            a = [(v - y * w) / (x - y) for v, w in zip([0] + a, a + [0])]
        out.append((x, sum(v * dirichlet_moment(shape, (k, 0)) for k, v in enumerate(a))))
    assert sum(w for _, w in out) == 1
    return out


def independent_integral(species):
    """Tensor interpolation of the likelihood in the signed transition basis."""
    total = F(0)
    marked = [F(0)] * len(OBS)
    grids = [quadrature(ab, len(OBS)) for ab in SHAPES]
    for (x, wx), (y, wy) in product(*grids[:2]):
        p = direct(species, (x, y))
        h, d = mechanism_laws(p)
        for (r, wr), (u, wu) in product(*grids[2:]):
            e = MAX_RATE * r
            affected = [e * (u * h[g] + (1 - u) * d[g]) for g in OBS]
            factors = [(1 - e) * p[g] + z for g, z in zip(OBS, affected)]
            w = wx * wy * wr * wu
            total += w * prod(factors)
            for i, a in enumerate(affected):
                marked[i] += w * a * prod(factors[:i] + factors[i + 1:])
    return total, marked


def check_continuous():
    trees = []
    flags = [F(0)] * len(OBS)
    for candidate in (AB, AC, AD):
        z = evidence(candidate)
        marked = [evidence(candidate, i) for i in range(len(OBS))]
        assert (z, marked) == independent_integral(candidate)
        assert all(0 <= x <= z for x in marked)
        trees.append(z)
        flags = [x + y for x, y in zip(flags, marked)]
    assert sum(trees) > 0
    print("Integrated tree posterior", [round(float(x / sum(trees)), 6) for x in trees])
    print("Integrated flag posterior", [round(float(x / sum(trees)), 6) for x in flags])


if __name__ == "__main__":
    check_branch()
    check_projections()
    check_mechanisms()
    check_continuous()
