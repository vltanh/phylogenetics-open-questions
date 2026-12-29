"""Independent checks of the uniform extremum using simplex and partition masks."""

from itertools import combinations, permutations, product
from math import comb


def partitions(n, k):
    """Enumerate unordered partitions via restricted growth of the blocks."""
    def visit(i, blocks):
        if i == n:
            if len(blocks) == k:
                yield tuple(tuple(b) for b in blocks)
            return
        if k - len(blocks) > n - i:
            return
        for block in blocks:
            block.append(i)
            yield from visit(i + 1, blocks)
            block.pop()
        if len(blocks) < k:
            yield from visit(i + 1, blocks + [[i]])

    yield from visit(0, [])


class Instance:
    def __init__(self, n, k):
        self.facets = list(combinations(range(n), k))
        self.bits = {q: 1 << i for i, q in enumerate(self.facets)}
        self.simplices = [self.mask(combinations(s, k))
                          for s in combinations(range(n), k + 1)]
        self.cuts = [self.mask(product(*p)) for p in partitions(n, k)]

    def mask(self, sets):
        return sum(self.bits[tuple(sorted(s))] for s in sets)

    def stable(self, missing):
        return all((s & missing).bit_count() != 1 for s in self.simplices)

    def decisive(self, missing):
        return all(cut & ~missing for cut in self.cuts)

    def terminal(self, missing):
        while True:
            old = missing
            for simplex in self.simplices:
                if (simplex & missing).bit_count() == 1:
                    missing &= ~simplex
            if missing == old:
                return missing


def five_cycle_construction(n, k):
    """Complement five cycle edges, clone one vertex, and add k-3 common vertices."""
    m = n - (k - 3)
    base = set(range(5))
    cone = set(range(m, n))
    for i in range(5):
        facet = base - {i, (i + 1) % 5}
        yield facet | cone
        if 0 in facet:
            for clone in range(5, m):
                yield (facet - {0}) | {clone} | cone


def smallest_anchored_families(instance, cap):
    """Find minimum stable decisive deficits up to cap, fixing the first facet.

    Every extension fixing a singleton must choose another face of the same
    simplex. Once stable, a decisive family is a candidate and every strict
    extension is larger. A nondecisive family keeps its cut under extension.
    """
    visited = set()
    candidates = set()

    def visit(missing):
        if missing in visited:
            return
        visited.add(missing)
        for simplex in instance.simplices:
            if (simplex & missing).bit_count() == 1:
                if missing.bit_count() == cap:
                    return
                choices = simplex & ~missing
                while choices:
                    bit = choices & -choices
                    choices ^= bit
                    visit(missing | bit)
                return
        if instance.decisive(missing):
            candidates.add(missing)

    visit(1)
    minimum = min(d.bit_count() for d in candidates)
    return minimum, {d for d in candidates if d.bit_count() == minimum}


def check_maximizer_orbit(n, instance, minimizers):
    """Generate the full relabelling orbit independently of the search."""
    example = list(five_cycle_construction(n, 4))
    orbit = {instance.mask([[p[i] for i in f] for f in example])
             for p in permutations(range(n))}
    assert minimizers == {d for d in orbit if d & 1}
    return len(orbit)


def main():
    six = Instance(6, 4)
    decisive_untraceable = []
    for missing in range(1 << len(six.facets)):
        if six.decisive(missing) and six.terminal(missing):
            decisive_untraceable.append(missing)
    optimum = min(m.bit_count() for m in decisive_untraceable)
    count = sum(m.bit_count() == optimum for m in decisive_untraceable)
    assert (optimum, count) == (5, 72)
    print(f"All {2**len(six.facets):,} six-taxon quartet families: "
          f"maximum coverage {comb(6, 4) - optimum}, {count} labelled maximizers.")
    for k, n in [(3, 5), (3, 6), (3, 7), (4, 7), (4, 8), (5, 7), (5, 8)]:
        instance = Instance(n, k)
        expected = 3 * (n - k) - 1
        minimum, minimizers = smallest_anchored_families(instance, expected)
        assert minimum == expected, (k, n, minimum)
        print(f"k={k}, n={n}: exhaustive minimum stable decisive deficit {minimum}.")
        if k == 4:
            count = check_maximizer_orbit(n, instance, minimizers)
            assert count == {7: 1260, 8: 3360}[n]
            print(f"  One relabelling class, {count:,} labelled maximizers.")
    pairs = [(k, n) for k in range(3, 7) for n in range(k + 2, 12)]
    for k, n in pairs:
        instance = Instance(n, k)
        missing = instance.mask(five_cycle_construction(n, k))
        assert missing.bit_count() == 3 * (n - k) - 1
        assert instance.stable(missing) and instance.decisive(missing)
    print(f"Five-cycle construction verified for {len(pairs)} (k,n) pairs through n=11.")


if __name__ == "__main__":
    main()
