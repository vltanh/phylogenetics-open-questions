"""Exact integer affine-gap checks on DNA. No third-party dependencies."""
from collections import Counter
from itertools import combinations, product

# Representatives all avoid A, the marker in the two alternatives.
CLASSES = (("CT", "AG"), ("GT", "AC"), ("CG", "AT"))
CLASS_OF = {frozenset(pair): i for i, pairs in enumerate(CLASSES) for pair in pairs}


def affine(x, y, rates, e, g, *, end=None, opposite=True):
    """Minimize over actual paths, optionally discount boundary gap runs."""
    n = len(y)
    # A strict upper bound on every optimum, including boundary subproblems.
    inf = (len(x) + n + 2) * (max(*rates, e + g, *(end or (0, 0))) + 1)
    et, gt = (e, g) if end is None else end
    prev = [(0, inf, inf)] + [(inf, inf, et * j + gt) for j in range(1, n + 1)]
    for i, a in enumerate(x, 1):
        row = [(inf, et * i + gt, inf)]
        for j, b in enumerate(y, 1):
            value = 0 if a == b else rates[CLASS_OF[frozenset((a, b))]]
            ec, gc = (et, gt) if j == n else (e, g)
            er, gr = (et, gt) if i == len(x) else (e, g)
            m, d, ins = prev[j]
            deletion = ec + min(m + gc, d, ins + gc if opposite else inf)
            m, d, ins = row[-1]
            insertion = er + min(m + gr, ins, d + gr if opposite else inf)
            row.append((value + min(prev[j - 1]), deletion, insertion))
        prev = row
    return min(prev[-1])


def local_score(x, y, match, mismatch, first, extend):
    """Smith-Waterman score with an affine cost first + (length-1)*extend."""
    neg = -(len(x) + len(y) + 1) * (first + extend + match + mismatch)
    prev = [(0, neg, neg)] * (len(y) + 1)
    result = 0
    for a in x:
        row = [(0, neg, neg)]
        for j, b in enumerate(y, 1):
            m, d, ins = prev[j]
            deletion = max(m - first, d - extend, ins - first)
            m, d, ins = row[-1]
            insertion = max(m - first, ins - extend, d - first)
            diagonal = max(0, max(prev[j-1]) + (match if a == b else -mismatch))
            row.append((diagonal, deletion, insertion))
            result = max(result, diagonal, deletion, insertion)
        prev = row
    return result


def example():
    # In order: both orientations of each of CT, GT, CG, then one deletion
    # and one insertion. Intervening words and flanks are shared verbatim.
    atoms = [pair for u, _ in CLASSES for pair in (tuple(u), tuple(reversed(u)))]
    atoms.extend([("G", ""), ("", "G")])
    guards = ["CGTCG", "TGGCT", "CTCGT", "GGCTC", "TGCTG", "CTGGC", "GTTCG"]
    front, back = "TCGGTCGC", "GCCTGTCC"
    xcore, ycore = zip(*atoms)
    def guarded(parts):
        return front + parts[0] + "".join(a + b for a, b in zip(guards, parts[1:])) + back
    x, y = guarded(xcore), guarded(ycore)
    h = len(x)
    k = 16
    marker = "A" * (h - k)
    assert Counter(marker + x) == Counter(y + marker)
    return marker + x, y + marker, h, h - k


def sample_points():
    # The section e=4 and the l1 ball of radius 2 about this wall point.
    # The candidate functions agree where sum(rates) + g + e = 16e.
    center = (14, 15, 16, 15)
    for i in range(4):
        for v in (-2, 2):
            yield tuple(a + (v if j == i else 0) for j, a in enumerate(center))
    for i, j in combinations(range(4), 2):
        for v in (-1, 1):
            yield tuple(a + (v if k == i else -v if k == j else 0)
                        for k, a in enumerate(center))
    yield center


def intron_summaries(mismatch, extension, opening, terminal=None):
    """Optimal summary vectors, with terminal spaces separate for free ends.
    The two ungapped strings are from the first displayed CG9935-RA alignment
    of Dewey et al., doi:10.1371/journal.pcbi.0020073.
    """
    x = "GTAAGTTTGTTTATATTTTTTTTTTTTTGAAGTGACAAATAGCACTTATAAATATACTTAG"
    y = "GTTCGTTAACACATGAAATTCCATCGCCTGATTGTTCACTATCTAACTAACGAATTTTAG"
    assert (len(x), len(y)) == (61, 60)
    weights = (mismatch, extension, opening, terminal or 0)

    def score(v):
        return sum(a * b for a, b in zip(v, weights))

    def best(vectors):
        values = {v: score(v) for v in vectors}
        optimum = min(values.values(), default=None)
        return {v for v in values if values[v] == optimum}

    def moves(previous, mode, *, unequal=0, at_end=False):
        terminal_gap = mode != 0 and at_end and terminal is not None
        for before, vectors in enumerate(previous):
            internal = mode != 0 and not terminal_gap
            for m, spaces, runs, ends in vectors:
                yield (m + unequal, spaces + internal, runs + (internal and before != mode),
                       ends + terminal_gap)

    prev = []
    for i in range(len(x) + 1):
        row = []
        for j in range(len(y) + 1):
            if i == j == 0:
                row.append(({(0, 0, 0, 0)}, set(), set()))
                continue
            diagonal = best(moves(prev[j-1], 0, unequal=x[i-1] != y[j-1])) if i and j else set()
            delete = best(moves(prev[j], 1, at_end=j in (0, len(y)))) if i else set()
            insert = best(moves(row[-1], 2, at_end=i in (0, len(x)))) if j else set()
            row.append((diagonal, delete, insert))
        prev = row
    result = best(set.union(*prev[-1]))
    numeric = affine(x, y, (mismatch,) * 3, extension, opening,
                     end=None if terminal is None else (terminal, 0))
    assert all(score(v) == numeric for v in result)
    return result


def check():
    x, y, h, length = example()
    for point in sample_points():
        *rates, opening = point
        extension = 4
        one = 2 * h * extension + 2 * opening
        two = 2 * length * extension + 2 * opening + 2 * (sum(rates) + extension + opening)
        for opposite in (False, True):
            assert affine(x, y, rates, extension, opening, opposite=opposite) == min(one, two), point

    charged = intron_summaries(18, 6, 19)
    assert charged == {(6,47,7,0), (8,41,7,0), (12,29,7,0)}
    assert intron_summaries(1799,600,1900) == {(12,29,7,0)}
    assert intron_summaries(1801,600,1900) == {(6,47,7,0)}
    free = intron_summaries(18,6,19,terminal=5)
    assert free == {(12,25,6,4)}
    print("Published fly introns: charged", sorted(charged), "free", sorted(free))
    checked = 0
    for x0, y0 in product(("", "A", "C", "AC", "CA", "CCA", "TAC"), repeat=2):
        for rates, e, g in [((1, 3, 2), 2, 8), ((4, 3, 5), 1, 2), ((10, 8, 6), 1, 0)]:
            bare = affine(x0, y0, rates, e, g)
            assert affine("AG" + x0 + "TA", "AG" + y0 + "TA", rates, e, g) == bare
            checked += 1
    # The unambiguous EDNAFULL score gauge, doubled to use integers.
    rates, e, g = (18, 18, 18), 6, 19
    base = affine(x, y, rates, e, g)
    flank = "CGTCCGATGCACTG" * 8
    assert affine(flank + x + flank, flank + y + flank, rates, e, g, end=(5, 0)) == base
    local = local_score(flank + x + flank, flank + y + flank, 10, 8, 20, 1)
    assert local == 10 * (len(x) + 2 * len(flank)) - base
    print(f"K81: length {len(x)}, {sum(1 for _ in sample_points())} exact costs "
          "under each gap-transition convention.")
    print(f"Common-flank checks: {checked}. Free-terminal and local EDNAFULL-gauge checks passed.")


if __name__ == "__main__":
    check()
