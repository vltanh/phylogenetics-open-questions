"""Alignment with a fixed integral metric, with '-' reserved for gaps."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import ceil, prod
import json
import sys

GAP = "-"


def metric(words, costs=None):
    symbols = sorted(set("".join(words)) | {GAP})
    if not words or any(GAP in w for w in words):
        raise ValueError("Provide a nonempty list of ungapped strings")
    d = {(x, y): int(x != y) if costs is None else costs[x][y]
         for x in symbols for y in symbols}
    for (x, y), v in d.items():
        if (type(v) is not int or v < 0 or (x == y) != (v == 0) or d[y, x] != v
                or any(v > d[x, z] + d[z, y] for z in symbols)):
            raise ValueError("Expected a symmetric integral metric")
    return d


def score(rows, d):
    assert len(set(map(len, rows))) == 1
    return sum(d[a, b] for col in zip(*rows) for a, b in combinations(col, 2))


def exact(words, d):
    kinds = tuple(dict.fromkeys(words))
    weights = Counter(words)
    end = tuple(map(len, kinds))
    best = {}
    for point in product(*(range(i+1) for i in end)):
        if not any(point):
            best[point] = (0, None, ())
            continue
        options = []
        for move in product(*((0, 1) if p else (0,) for p in point)):
            if not any(move):
                continue
            prev = tuple(p-s for p, s in zip(point, move))
            col = tuple(w[t] if s else GAP for w, t, s in zip(kinds, prev, move))
            add = sum(weights[u]*weights[v]*d[a, b]
                      for (u, a), (v, b) in combinations(zip(kinds, col), 2))
            options.append((best[prev][0] + add, prev, col))
        best[point] = min(options)
    result = {w: [] for w in kinds}
    while any(end):
        _, end, col = best[end]
        for w, a in zip(kinds, col):
            result[w].append(a)
    return ["".join(reversed(result[w])) for w in words]


def pair(a, b, d):
    x, y = exact([a, b], d)
    letters = []
    ins = [""]
    for v, u in zip(x, y):
        if v == GAP:
            ins[-1] += u
        else:
            letters.append(u)
            ins.append("")
    return score([x, y], d), ("".join(letters), tuple(ins))


def clean(rows):
    useful = [col for col in zip(*rows) if any(a != GAP for a in col)]
    return ["".join(col[i] for col in useful) for i in range(len(rows))]


def expand(scripts):
    """Insert each private letter opposite gaps in every other row."""
    rows = [[] for _ in scripts]
    size = len(scripts[0][0])
    for j in range(size+1):
        for i, (_, ins) in enumerate(scripts):
            if ins[j]:
                for t, row in enumerate(rows):
                    row.append(ins[j] if i == t else GAP*len(ins[j]))
        if j < size:
            for i, (x, _) in enumerate(scripts):
                rows[i].append(x[j])
    return clean(["".join(row) for row in rows])


def cover(words, d, h):
    """Return an alignment and an additive upper bound on its excess."""
    if h < 1:
        raise ValueError("A cover needs a representative")
    distinct = tuple(dict.fromkeys(words))
    links = {(u, v): pair(u, v, d) for u in distinct for v in distinct}

    def mapping(reps):
        return [min(reps, key=lambda u: links[u, w][0]) for w in words]

    total, targets = min((sum(links[u, w][0] for u, w in zip(target, words)), target)
                         for subset in combinations(distinct, min(h, len(distinct)))
                         for target in [mapping(subset)])
    base = exact(targets, d)
    paths = []
    for u, w, row in zip(targets, words, base):
        _, (y, ins) = links[u, w]
        chars, extra = [], [ins[0]]
        i = 0
        for x in row:
            if x == GAP:
                chars.append(GAP)
                extra.append("")
            else:
                chars.append(y[i])
                i += 1
                extra.append(ins[i])
        paths.append(("".join(chars), tuple(extra)))
    return expand(paths), 2*(len(words)-1)*total


def guard_positions(word, left, right, r, t):
    """Positions are zero based. Intervals are half open."""
    edge = r*(t+2)
    if right-left <= 2*edge:
        return set(range(left, right))
    lo, hi = left+r, right-r
    length = 2*r+1
    marked = []
    i = lo
    while i+length <= hi:
        if any(word[i:i+length-p] == word[i+p:i+length] for p in range(1, r+1)):
            i += 1
        else:
            marked.append((i, i+length))
            i += length
    if len(marked) > 2*(t+1):
        marked = marked[:t+1] + marked[-t-1:]
    out = set()
    for a, b in [(left, lo), *marked, (hi, right)]:
        out.update(range(max(left, a-edge), min(right, b+edge)))
    return out


def allowed(word, links, eta, B):
    k = len(links)
    r = 2*B
    t = (2*r+1)**2 * B
    weight = [sum(int(v[i] != a) + len(ins[i+1]) for v, ins in links)
              for i, a in enumerate(word)]
    selected = set()
    i = 0
    while i < len(word):
        if weight[i] > eta*k/2:
            selected.add(i)
            i += 1
            continue
        j, used = i, 0
        while j < len(word) and used + weight[j] <= eta*k/2:
            used += weight[j]
            j += 1
        selected.update(guard_positions(word, i, j, r, t))
        i = j
    return selected


def guesses(word, letters, allowed_positions, units, eta):
    slots = [0] + [i+1 for i in sorted(allowed_positions)]
    symbols = sorted(letters)
    labels = [(i+1, 0, c) for i in sorted(allowed_positions) for c in symbols if c != word[i]]
    labels += [(i, j, c) for i in slots for j in range(1, units+1)
               for c in [""] + [a for a in symbols if a != GAP]]
    for length in range(2*units+1):
        for tokens in combinations_with_replacement(labels, length):
            freq = Counter(tokens)
            marks = {(i, j) for i, j, c in freq if not c}
            if (len(marks) > units or length-len(marks) > units
                    or any(freq[i, j, ""] > 1 or (j > 1 and (i, j-1) not in marks)
                           for i, j in marks)
                    or any(j and (i, j) not in marks for i, j, _ in freq)):
                continue
            start = {}
            tape = []
            for i in range(len(word)+1):
                if i:
                    start[i, 0] = len(tape)
                    tape.append(word[i-1])
                j = 1
                while (i, j) in marks:
                    start[i, j] = len(tape)
                    tape.append(GAP)
                    j += 1
            needs = {(start[i, j], c): value*eta
                     for (i, j, c), value in freq.items() if c}
            if all(v <= 1 for v in needs.values()):
                yield "".join(tape), needs

def row_paths(tape, word, d, price, cap):
    # For each cost retain a maximum reward path.
    best = defaultdict(dict)
    best[0, 0][0] = (0, "", ("",))
    for i in range(len(tape)+1):
        for j in range(len(word)+1):
            for cost, (gain, row, slots) in best[i, j].items():
                def extend(a, di, dj):
                    val = cost+d[tape[i] if di else GAP, a]
                    target = best[i+di, j+dj]
                    new = gain + (price.get((i, a), 0) if di else 0)
                    if val > cap or (val in target and target[val][0] >= new):
                        return
                    if di:
                        target[val] = (new, row+a, slots+("",))
                    else:
                        target[val] = (new, row, slots[:-1]+(slots[-1]+a,))
                if i < len(tape):
                    extend(GAP, 1, 0)
                    if j < len(word):
                        extend(word[j], 1, 1)
                if j < len(word):
                    extend(word[j], 0, 1)
    return best[len(tape), len(word)]


def oracle(tape, words, anchor, d, price, cap):
    choices = {0: (0, [])}
    for pos, w in enumerate(words):
        new = {}
        if pos == anchor:
            paths = {0: (0, tape, ("",)*(len(tape)+1))}
        else:
            paths = row_paths(tape, w, d, price, cap)
        for left, (gain, prefix) in choices.items():
            for right, (v, row, ins) in paths.items():
                cost = left+right
                if cost <= cap and (cost not in new or new[cost][0] < v+gain):
                    new[cost] = (v+gain, prefix+[(row, ins)])
        choices = new
    if choices:
        return max(choices.values(), key=lambda a: a[0])[1]


def pair_bill(first, second, d):
    (x, u), (y, v) = first, second
    return (sum(d[a, b] for a, b in zip(x, y))
            + sum(d[GAP, a] for part in u+v for a in part))


def rounding(history, d):
    # Draw each row independently from its marginal, by conditional expectation.
    rows = [list(x) for x in zip(*history)]
    times = len(history)
    for i, options in enumerate(rows):
        def cost(path):
            return sum((times//len(other))*sum(pair_bill(path, u, d) for u in other)
                       for j, other in enumerate(rows) if i != j)
        rows[i] = [min(options, key=cost)]
    return expand([x[0] for x in rows])


def trial(tape, words, anchor, d, needs, cap, eta):
    k = len(words)
    deficit = {key: 0 for key in needs}
    history = []
    for j in range(max(1, ceil(len(needs)/eta**2))):
        price = {key: max(0, value) for key, value in deficit.items()}
        paths = oracle(tape, words, anchor, d, price, cap)
        if paths is None:
            return None
        history.append(paths)
        for (i, a), x in needs.items():
            deficit[i, a] += x - Fraction(sum(row[i] == a for row, _ in paths), k)
        if all(v <= (j+1)*eta for v in deficit.values()):
            break
    return rounding(history, d)


def approximate(words, d, eps):
    if eps <= 0:
        raise ValueError("Positive precision required")
    k = len(words)
    W = sum(pair(x, y, d)[0] for x, y in combinations(words, 2))
    if W == 0:
        return list(words)
    m = max(d.values())
    q = len({a for a, _ in d})
    eta = min(Fraction(eps), Fraction(1))/(10+40*m*q)
    B = ceil(8*W/(eta*k*k))
    units = ceil(20*W/(eta*k*k))
    size = k+sum(map(len, words))
    states = prod(len(w)+1 for w in set(words))
    if states <= max(1024, size**2) or states.bit_length() <= B:
        return exact(words, d)
    bound = (1+eps)*W
    best = None
    todo = []
    for center, w in enumerate(words):
        links = [pair(w, v, d) for v in words]
        spend = sum(c for c, _ in links)
        if spend*k > 4*W:
            continue
        paths = [path for _, path in links]
        star = expand(paths)
        if best is None or score(star, d) < score(best, d):
            best = star
        if score(best, d) <= bound:
            return best
        todo.append((center, paths, spend))
    for center, paths, spend in todo:
        w = words[center]
        positions = allowed(w, paths, eta, B)
        for tape, needs in guesses(w, {a for a, _ in d}, positions, units, eta):
            for cap in range(spend, (20*W)//k+1):
                out = trial(tape, words, center, d, needs, cap, eta)
                if out is not None and score(out, d) < score(best, d):
                    best = out
                    if score(best, d) <= bound:
                        return best
    return best


if __name__ == "__main__":
    data = json.load(sys.stdin)
    words = data["words"]
    d = metric(words, data.get("costs"))
    if "representatives" in data:
        result, allowance = cover(words, d, data["representatives"])
        print(json.dumps(dict(alignment=result, score=score(result, d), additive=allowance)))
    else:
        result = approximate(words, d, Fraction(str(data.get("epsilon", "1/2"))))
        print(json.dumps(dict(alignment=result, score=score(result, d))))
