"""Unweighted metric alignment by stars and by pairs of guide rows."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
import sys

GAP = "-"


def metric(words, costs):
    if not words or not all(isinstance(w, str) and GAP not in w for w in words):
        raise ValueError("Expected a nonempty list of ungapped strings")
    alphabet = sorted(set("".join(words)) | {GAP})
    if costs is None:
        return alphabet, lambda a, b: int(a != b)
    table = {(a, b): F(costs[a][b]) for a, b in product(alphabet, repeat=2)}

    def d(a, b):
        return table[a, b]

    for a, b, c in product(alphabet, repeat=3):
        if (d(a, b) != d(b, a) or d(a, b) > d(a, c) + d(c, b)
                or (d(a, b) != 0 if a == b else d(a, b) <= 0)):
            raise ValueError("Expected metric costs including the gap")
    return alphabet, d


def align(guide, word, d):
    """Match a word to a fixed profile, charging its cost to every guide row."""
    cols = list(zip(*guide))
    blank = (GAP,) * len(guide)
    n, m = len(cols), len(word)
    price = {(0, 0): 0}
    pred = {}
    for i in range(n+1):
        for j in range(m+1):
            if not (i or j):
                continue
            choices = []
            for u, v in ((1, 1), (1, 0), (0, 1)):
                if u <= i and v <= j:
                    x = cols[i-1] if u else blank
                    y = word[j-1] if v else GAP
                    fee = price[i-u, j-v] + sum(d(a, y) for a in x)
                    choices.append((fee, (i-u, j-v, y)))
            price[i, j], pred[i, j] = min(choices, key=lambda pair: pair[0])
    ins = [[] for _ in range(n+1)]
    letters = [GAP] * n
    i, j = n, m
    while i or j:
        a, b, y = pred[i, j]
        if a == i:
            ins[i].append(y)
        else:
            letters[a] = y
        i, j = a, b
    return price[n, m], ("".join(letters), ["".join(reversed(s)) for s in ins])


def expand(anchor, script):
    x, slots = script
    aa, bb = [], []
    for i, s in enumerate(slots):
        aa.append(GAP * len(s))
        bb.append(s)
        if i < len(anchor):
            aa.append(anchor[i])
            bb.append(x[i])
    return "".join(aa), "".join(bb)


def split(a, b):
    x, slots = [], [[]]
    for u, v in zip(a, b):
        if u == GAP:
            if v != GAP:
                slots[-1].append(v)
        else:
            x.append(v)
            slots.append([])
    return "".join(x), ["".join(z) for z in slots]


def merge(scripts):
    letters, slots = zip(*scripts)
    rows = [[] for _ in letters]
    for j in range(len(slots[0])):
        width = sum(len(s[j]) for s in slots)
        pos = 0
        for out, x, s in zip(rows, letters, slots):
            out.append(GAP*pos + s[j] + GAP*(width-pos-len(s[j])))
            pos += len(s[j])
            if j < len(x):
                out.append(x[j])
    return ["".join(r) for r in rows]


def distances(w, text, d):
    """Compute the edit cost from w to each prefix of text."""
    row = [0]
    for b in text:
        row.append(row[-1] + d(GAP, b))
    for a in w:
        nxt = [row[0] + d(a, GAP)]
        for j, b in enumerate(text):
            nxt.append(min(row[j]+d(a, b), row[j+1]+d(a, GAP), nxt[j]+d(GAP, b)))
        row = nxt
    return row


def ambiguity(a, b, script, optimum, penalty, d):
    """Maximum script discrepancy less the penalty on excess pair cost."""
    x, slots = script
    n = len(b)
    weight = [0]
    for c in b:
        weight.append(weight[-1] + d(GAP, c))
    dp = {0: penalty * optimum}
    for i, s in enumerate(slots):
        nxt = {}
        for j, value in dp.items():
            prices = distances(s, b[j:], d)
            for k in range(j, n+1):
                base = value + prices[k-j] - penalty * (weight[k]-weight[j])
                if i == len(a):
                    if k == n:
                        nxt[k] = max(nxt.get(k, base), base)
                    continue
                for take in range(1 + int(k < n)):
                    y = b[k] if take else GAP
                    fee = base + d(x[i], y) - penalty*d(a[i], y)
                    nxt[k+take] = max(fee, nxt.get(k+take, fee))
        dp = nxt
    return dp[n]


def solve(words, costs=None, penalty=2):
    alphabet, d = metric(words, costs)
    penalty = F(penalty)
    if penalty < 0:
        raise ValueError("The excess cost penalty must be nonnegative")
    count = Counter(words)
    w = list(count)
    p = [F(count[a], len(words)) for a in w]
    idx = range(len(w))
    pair = list(product(idx, repeat=2))
    if len(w) == 1:
        return dict(alignment=words, score=0, lower=0, ratio=1)
    gamma = F(1, len(alphabet))
    D, P = {}, {}
    for i, j in pair:
        if i <= j:
            D[i, j], P[i, j] = align([w[i]], w[j], d)
            D[j, i] = D[i, j]
            u, v = expand(w[i], P[i, j])
            P[j, i] = split(v, u)
    r = [sum(p[j]*D[i, j] for j in idx) for i in idx]
    W = sum(p[i]*r[i] for i in idx)
    S = sum(t*t for t in p)
    T = sum(p[i]**2 * p[j]**2 * D[i, j] for i, j in pair)
    volume = sum(p[i] * sum(d(a, b) for a in w[i] for b in alphabet) for i in idx)
    best = chosen = None

    def consider(scripts):
        nonlocal best, chosen
        rows = merge(scripts)
        score = sum(p[i]*p[j]*sum(d(u, v) for u, v in zip(rows[i], rows[j]))
                    for i, j in pair)
        if best is None or score < best:
            best, chosen = score, dict(zip(w, rows))
        return score

    for i in idx:
        consider([P[i, j] for j in idx])
    R = H = 0
    for i, j in pair:
        if i == j:
            continue
        guides = expand(w[i], P[i, j])
        costs_z, scripts = zip(*(align(guides, z, d) for z in w))
        E = sum(p[t] * costs_z[t] for t in idx)
        value = consider(scripts)
        assert value + gamma*D[i, j] <= E
        alpha = ambiguity(w[i], w[j], P[i, j], D[i, j], penalty, d)
        H += p[i]*p[j]*max(0, gamma*D[i, j] - alpha)
        R += p[i]*p[j]*max(0, gamma*D[i, j] + r[i] + r[j] - E)
    bounds = dict(frequency=2*(W-T)/((1+S)*W), density=2-W/(2*volume),
                  profile=2-R/W, stability=2-2*H/((2+penalty)*W+H))
    return dict(alignment=[chosen[a] for a in words], score=best, lower=W,
                gain=R, stable=H, bounds=bounds, ratio=min(bounds.values()))


if __name__ == "__main__":
    json.dump(solve(**json.load(sys.stdin)), sys.stdout, default=str)
    print()
