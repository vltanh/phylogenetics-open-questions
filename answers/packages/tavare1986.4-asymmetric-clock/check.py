"""Direct checks from aggregate patterns, with independent enumeration of latent states."""

from itertools import product
from math import log, sqrt
from pathlib import Path
import json
from dates import fit, statistics, jackknife
from prepare import PATTERNS, pair

I = range(4)


def row(a, q, i):
    return [a*(i == j) + (1-a)*q[j] for j in I]


def reset(m, a, p):
    q = [(m[i]-a*p[i])/(1-a) for i in I]
    assert min(q) >= -1e-12 and abs(sum(q)-1) < 1e-12
    return q


def check_fit(counts, verbose=False):
    margins, same = statistics(counts)
    H, R, M = [list(map(float, m)) for m in margins]
    rm, hm, hr = map(float, same)
    def ip(x, y):
        return sum(a*b for a, b in zip(x, y))
    A = (hm+hr-ip(H, M)-ip(H, R))/2
    B = rm-ip(R, M)
    k = sqrt(A/B)
    c = [min(H[i]/k, R[i], M[i]) for i in I]
    order = sorted(I, key=c.__getitem__)
    m, a, b, d = (c[i] for i in order)
    t = sqrt(B/6 + m*m/4) - m/2
    z = (B/2 - a*b - a*d - b*d)/(a+b+d)
    f, left, right = fit(counts)
    for candidate, endpoint in (([m, t, t, t], right), ([z, a, b, d], left)):
        r = sum(candidate)
        h = k*r
        age = 80*log(r)/log(h)
        assert abs(float(endpoint.lo) - age) < 1e-10
        p = [candidate[order.index(i)]/r for i in I]
        x, y, w = reset(H, h, p), reset(R, r, p), reset(M, r, p)
        # Sum the full Markov distribution over the root and the rodent ancestor.
        triplets = {}
        for i, j, l in product(I, repeat=3):
            triplets[i, j, l] = sum(
                p[u]*row(h, x, u)[i]*row(k, p, u)[v]*row(r, y, v)[j]*row(r, w, v)[l]
                for u, v in product(I, repeat=2))
        assert abs(sum(triplets.values())-1) < 1e-12 and min(triplets.values()) >= -1e-12
        for i, target in enumerate(margins):
            for j in I:
                assert abs(sum(pr for word, pr in triplets.items() if word[i] == j)
                           - target[j]) < 1e-12
        matches = [sum(pr for word, pr in triplets.items() if word[i-1] == word[i-2])
                   for i in range(3)]
        assert abs(matches[0]-rm) < 1e-12
        assert abs(matches[1]+matches[2]-hm-hr) < 1e-12
        if verbose:
            print(f"age {age:.6f}, rate {-log(h)/80:.9f}, in ACGT order")
            for label, params in zip(("ancestral", "human", "rat", "mouse"), (p, x, y, w)):
                print(label, *(f"{max(0, val):.6f}" for val in params))
    return f, left, right


def main():
    assert pair("ABCD", "ACD", 8) == {0: 0, 2: 1, 3: 2}
    assert pair("ACD", "ABCD", 8) == {0: 0, 1: 2, 2: 3}
    expected = {
        "ALB": ([483,369,343], "31.843736 32.061938 32.870319",
                "3.320139 3.458914 3.341903 0.769341 0.511009"),
        "AFP": ([486,387,365], "34.622851 35.348970 35.811997",
                "3.613881 3.667340 3.634337 0.751568 0.601918"),
    }
    data = json.loads(Path(__file__).with_name("counts.json").read_text())
    for gene, (matches, ages, errors) in expected.items():
        samples = data[gene]["alignments"]
        c = samples["H8"]
        print(gene)
        obs = [sum(n for n, word in zip(c, PATTERNS) if word[i-1] == word[i-2])
               for i in range(3)]
        assert obs == matches
        if gene == "ALB":
            assert [sum(n for p, n in zip(PATTERNS, c) if p[:2] == xy)
                    for xy in ("TC", "CT")] == [73, 23]
            (h, r, _), _ = statistics(c)
            assert (h[3]*r[1] - h[1]*r[3]) * sum(c)**2 == 20555
        assert " ".join(v.show() for v in check_fit(c, True)) == ages
        assert " ".join(v.show() for v in jackknife(c)) == errors
        for key in ("R8", "M8", "H4"):
            check_fit(samples[key])
    print("Verified branch fits, calibrated moments, ages and jackknife calculations.")


if __name__ == "__main__":
    main()
