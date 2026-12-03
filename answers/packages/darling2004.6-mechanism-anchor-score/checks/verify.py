"""Independent finite checks of score and complete breakpoint formulas."""

from fractions import Fraction
from itertools import combinations
from math import comb, prod
from random import Random

from anchors import (
    Anchor, Hypothesis, LAYOUTS, cell_representatives, chain_score, cut_cells,
    fit_inversion, fit_swap, profile_kind, score_hypotheses, template_pieces,
)


def literal_map(n, kind, cuts):
    word = tuple((i, 1) for i in range(n))
    if kind == "collinear":
        return word
    a, b, *tail = cuts
    if kind == "inversion":
        return word[:a] + tuple((i, -1) for i in range(b-1, a-1, -1)) + word[b:]
    c, = tail
    left = word[a:b]
    right = word[b:c]
    if kind == "left_inverted_move":
        left = tuple((i, -1) for i in range(b-1, a-1, -1))
    if kind == "right_inverted_move":
        right = tuple((i, -1) for i in range(c-1, b-1, -1))
    return word[:a] + right + left + word[c:]


def literal_image(word, cuts, anchor):
    if any(anchor.x0 < c < anchor.x1 for c in cuts):
        return None
    image = [(at, sign) for at, (i, sign) in enumerate(word) if anchor.x0 <= i < anchor.x1]
    if len(image) != anchor.x1-anchor.x0 or not all(s == anchor.direction for _, s in image):
        return None
    lo, hi = image[0][0], image[-1][0]+1
    if hi-lo != len(image):
        return None
    return lo, hi


def brute_chain(n, kind, cuts, anchors):
    trace = literal_map(n, kind, cuts)
    usable = [i for i, a in enumerate(anchors) if literal_image(trace, cuts, a) is not None]
    score, mass = 0, Fraction(1)
    for length in range(1, len(usable)+1):
        for selected in combinations(usable, length):
            by_order = sorted(selected, key=lambda i: literal_image(trace, cuts, anchors[i]))
            if any(literal_image(trace, cuts, anchors[a])[1]
                   > literal_image(trace, cuts, anchors[b])[0] or anchors[a].y1 > anchors[b].y0
                   for a, b in zip(by_order, by_order[1:])):
                continue
            score = max(score, sum(anchors[i].score for i in selected))
            mass += prod(anchors[i].factor for i in selected)
    return score, mass


def verify_profiles(rng):
    checked = 0
    for _ in range(35):
        n = rng.randrange(3, 8)
        anchors = []
        for j in range(8):
            length = rng.randrange(1, min(n, 3)+1)
            x, y = (rng.randrange(0, n-length+1) for _ in range(2))
            anchors.append(Anchor(x, x+length, y, y+length, rng.choice((-1, 1)),
                                  rng.randrange(-3, 5), Fraction(rng.randrange(0, 5), 2)))
        for kind, layout in LAYOUTS.items():
            k = len(layout)-1
            actual = list(combinations(range(n+1), k))
            exact = []
            for cuts in actual:
                expected = brute_chain(n, kind, cuts, anchors)
                real = chain_score(template_pieces(n, kind, cuts), anchors)
                assert (real.best, real.mass) == expected
                assert sum(anchors[i].score for i in real.chain) == real.best
                literal = literal_map(n, kind, cuts)
                assert all(literal_image(literal, cuts, anchors[i]) is not None
                           for i in real.chain)
                assert all(literal_image(literal, cuts, anchors[a])[1] <=
                           literal_image(literal, cuts, anchors[b])[0] and
                           anchors[a].y1 <= anchors[b].y0
                           for a, b in zip(real.chain, real.chain[1:]))
                checked += 1
                exact.append(expected)
            representatives = tuple(cell_representatives(cut_cells(n, anchors), k))
            assert sum(size for _, size in representatives) == comb(n+1, k)
            best, cuts, average = profile_kind(n, kind, tuple(anchors))
            assert best.best == max(s for s, _ in exact)
            assert average == sum(z for _, z in exact) / len(exact)
    return checked


def sample_diagnostics(rng):
    checked = [0, 0]
    for kind in ("inversion", "left_moves_right"):
        n = 9
        k = len(LAYOUTS[kind])-1
        all_cuts = tuple(combinations(range(n+1), k))
        for _ in range(430):
            cuts = rng.choice(all_cuts)
            word = literal_map(n, kind, cuts)
            samples = []
            for x in rng.sample(range(n), rng.randrange(1,n+1)):
                y, sign = next((j, sign) for j, (i, sign) in enumerate(word) if i == x)
                samples.append(Anchor(x,x+1,y,y+1,sign))
            if rng.randrange(4) == 0:
                x, y = (rng.randrange(n) for _ in range(2))
                samples.append(Anchor(x,x+1,y,y+1,rng.choice((-1,1))))
            if kind == "inversion":
                if not any(a.direction == -1 for a in samples):
                    continue
                result = fit_inversion(n, samples)
                if result is None:
                    actual = []
                else:
                    centre, lo, hi = result
                    actual = [(a, centre-a) for a in range(lo, hi+1)]
                which = 0
            else:
                if not any(a.y0 > a.x0 for a in samples) or not any(
                    a.y0 < a.x0 for a in samples
                ):
                    continue
                result = fit_swap(n, samples)
                if result is None:
                    actual = []
                else:
                    alpha, beta, lo, hi = result
                    actual = [(a, a+alpha, a+alpha+beta) for a in range(lo, hi+1)]
                which = 1
            expected = []
            for choice in all_cuts:
                trace = literal_map(n, kind, choice)
                if all(literal_image(trace, choice, x) == (x.y0,x.y1) for x in samples):
                    expected.append(choice)
            assert actual == expected, (kind, samples, actual, expected)
            checked[which] += 1
    return checked


def witnesses():
    anchors = (Anchor(0,2,0,2,1), Anchor(9,11,9,11,-1), Anchor(18,20,18,20,1))
    assert fit_inversion(20, anchors) == (20, 2, 9)
    cuts = (2,5,13)
    word = literal_map(16, "left_moves_right", cuts)
    assert word == literal_map(16, "right_moves_left", cuts)
    complete = tuple(Anchor(i,i+1,j,j+1,sign) for j, (i,sign) in enumerate(word))
    assert fit_swap(16, complete) == (3,8,2,2)
    variants = (Hypothesis("left block moves right", "left_moves_right", cuts, prior=Fraction(1,4)),
                Hypothesis("right block moves left", "right_moves_left", cuts, prior=Fraction(3,4)))
    best, marginal = score_hypotheses(16, complete, variants)
    assert best[0] == 16
    assert marginal == {"left block moves right": Fraction(1,4),
                        "right block moves left": Fraction(3,4)}


if __name__ == "__main__":
    rng = Random(1402)
    checked = verify_profiles(rng)
    inversion, transfer = sample_diagnostics(rng)
    witnesses()
    print(f"Verified {checked:,} template scores against literal candidate sets.")
    print(f"Compared complete breakpoint domains on {inversion} inversion and {transfer} swap inputs.")
    print("Checked inversion length ambiguity and equal evidence for two fully anchored move hypotheses.")
