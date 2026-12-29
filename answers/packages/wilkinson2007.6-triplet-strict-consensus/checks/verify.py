"""Exact split certificates and binary-tree cross-checks."""

import json
from functools import lru_cache
from pathlib import Path

import verify_nonbinary
import verify_profiles

ROOT = Path(__file__).resolve().parent
DATA = json.loads((ROOT / "certificate.json").read_text())


def freeze(t):
    return t if isinstance(t, int) else tuple(map(freeze, t))


def leaves(t):
    return 1 << t if isinstance(t, int) else leaves(t[0]) | leaves(t[1])


def clusters(t):
    return (
        {leaves(t)}
        if isinstance(t, int)
        else {leaves(t)} | clusters(t[0]) | clusters(t[1])
    )


def separates(A, q):
    a, b, c = q
    return bool(A >> a & 1 and A >> b & 1 and not (A >> c & 1))


def displays(t, q):
    return any(separates(A, q) for A in clusters(t))


def cross(A, B, q):
    a, b, c = q
    return bool(
        (A >> a & 1 and A >> b & 1 and B >> c & 1)
        or (B >> a & 1 and B >> b & 1 and A >> c & 1)
    )


@lru_cache(None)
def binary_trees(S):
    if S & (S - 1) == 0:
        return (S.bit_length() - 1,)
    first = S & -S
    result = []
    A = (S - 1) & S
    while A:
        B = S ^ A
        if B and A & first:
            result.extend((l, r) for l in binary_trees(A) for r in binary_trees(B))
        A = (A - 1) & S
    return tuple(result)


P = tuple(map(freeze, DATA["inputs"]))
W = freeze(DATA["witness"])
Q = [
    (a, b, c)
    for a in range(6)
    for b in range(a + 1, 6)
    for c in range(6)
    if c not in (a, b)
]
weights = [(q, sum(displays(t, q) for t in P)) for q in Q]
weights = [(q, w) for q, w in weights if w]
assert [[list(q), w] for q, w in weights] == DATA["weights"]
assert len(set(P)) == 4
assert all(leaves(t) == 63 for t in P + (W,))
assert all(sum(displays(t, q) for q in Q) == 20 for t in P)
assert all(not displays(t, (0, 2, 1)) for t in P)
assert displays(W, (0, 2, 1))


def score(t):
    return sum(w for q, w in weights if displays(t, q))


def cross_score(A, B):
    return sum(w for q, w in weights if cross(A, B, q))


pairs = 0
U = DATA["bounds"]
for A in range(64):
    for B in range(64):
        if A & B:
            continue
        pairs += 1
        assert U[A] + U[B] + cross_score(A, B) <= U[A | B]
assert pairs == 729 and U[63] == 40
for key, V in DATA["avoiding"].items():
    F = int(key)
    for A in range(64):
        for B in range(64):
            if A & B or F in (A, B, A | B):
                continue
            assert V[A] + V[B] + cross_score(A, B) <= V[A | B]
    assert V[63] == 39

TS = binary_trees(63)
assert len(TS) == 945
scores = [(score(t), t) for t in TS]
assert max(s for s, _ in scores) == 40
optima = [t for s, t in scores if s == 40]
assert len(optima) == 1 and optima[0] == W
assert max(s for s, t in scores if t != W) == 39
assert list(map(score, P)) == [39, 32, 34, 39]
for F in [33, 49, 57, 61]:
    assert max(s for s, t in scores if F not in clusters(t)) == 39

# Every proper contraction of W loses at least two supported triplets.
forced = [33, 49, 57, 61]
contractions = []
for mask in range(16):
    kept = [A for j, A in enumerate(forced) if mask >> j & 1]
    contractions.append(
        sum(w for q, w in weights if any(separates(A, q) for A in kept))
    )
assert contractions[15] == 40
assert max(contractions[:15]) == 38


# Maximality of the witness hierarchy is independent of candidate enumeration.
def laminar(A, B):
    return A & B in (0, A, B)


trivial = {0, 1, 2, 4, 8, 16, 32, 63}
for A in range(64):
    if A not in trivial and all(laminar(A, F) for F in forced):
        assert A in forced

assert contractions == [0, 8, 20, 22, 24, 28, 32, 34, 18, 24, 32, 34, 30, 34, 38, 40]
print("PASS binary optima, split certificates and witness contractions")
if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    verify_nonbinary.main()
    verify_profiles.main()
