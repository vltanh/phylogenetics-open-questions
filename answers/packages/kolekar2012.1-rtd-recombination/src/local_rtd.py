"""Ordered return features, exact path fitting and bounded error localization.

A row corresponds to an ordered string fragment. Column numbers are the
template labels. A switch is indexed by the first slot carrying the next label.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Iterable, Sequence

from rtd_mosaic import Moments, raw_returns

Scalar = int | Fraction
Matrix = Sequence[Sequence[Scalar]]
Pair = tuple[Fraction, Fraction]


def feature(fragment: str, word: str) -> Pair:
    """Mean and population variance of gaps. An empty gap list gives zeros."""
    gaps = raw_returns(fragment, word)
    return Moments(len(gaps), sum(gaps), sum(d*d for d in gaps)).mean_variance()


def costs(fragments: Sequence[str], templates: Sequence[str],
          panel: Iterable[str]) -> tuple[tuple[Fraction, ...], ...]:
    """Squared discrepancies over a set of nonempty words."""
    words = tuple(dict.fromkeys(panel))
    if not fragments or not templates or any(not w for w in words):
        raise ValueError("supply fragments, templates and nonempty panel words")

    def vector(s: str) -> tuple[Pair, ...]:
        return tuple(feature(s, w) for w in words)

    def row(q: tuple[Pair, ...]) -> tuple[Fraction, ...]:
        return tuple(sum(((a-c)**2 + (b-d)**2 for (a, b), (c, d) in zip(q, ref)),
                         Fraction()) for ref in refs)

    refs = tuple(map(vector, templates))
    return tuple(row(vector(s)) for s in fragments)


def boundaries(path: Sequence[int]) -> tuple[int, ...]:
    return tuple(i for i in range(1, len(path)) if path[i-1] != path[i])


def _rational(x: Scalar) -> Fraction:
    if not isinstance(x, (int, Fraction)):
        raise TypeError("use integers or fractions for exact comparisons")
    return Fraction(x)


def _matrix(c: Matrix) -> tuple[tuple[Fraction, ...], ...]:
    if not c or not c[0] or any(len(row) != len(c[0]) for row in c):
        raise ValueError("supply a nonempty rectangular loss matrix")
    return tuple(tuple(map(_rational, row)) for row in c)


@dataclass(frozen=True)
class Fit:
    path: tuple[int, ...]
    optimum: Fraction
    pure: Fraction

    @property
    def gain(self) -> Fraction:
        return self.pure - self.optimum


def fit(c: Matrix, penalty: Scalar) -> Fit:
    """Optimize data cost plus a nonnegative charge per switch.

    Ties in each column favour keeping its label. Ties for a global
    minimum favour the smallest index.
    """
    tau = _rational(penalty)
    if tau < 0:
        raise ValueError("negative switch penalty")
    matrix = _matrix(c)
    labels = range(len(matrix[0]))
    score = matrix[0]
    back = []
    for row in matrix[1:]:
        b = min(labels, key=score.__getitem__)
        alt = score[b] + tau
        back.append(tuple(a if score[a] <= alt else b for a in labels))
        score = tuple(row[a] + min(score[a], alt) for a in labels)
    path = [min(labels, key=score.__getitem__)]
    optimum = score[path[0]]
    for parent in reversed(back):
        path.append(parent[path[-1]])
    return Fit(tuple(reversed(path)), optimum, min(map(sum, zip(*matrix))))


def regret(c: Matrix, penalty: Scalar, path: Sequence[int]) -> Fraction:
    """The objective of a proposed history minus the optimum."""
    result = fit(c, penalty)
    if len(path) != len(c) or any(a not in range(len(c[0])) for a in path):
        raise ValueError("invalid history")
    return (sum(row[a] for row, a in zip(c, path))
            + penalty * len(boundaries(path)) - result.optimum)


def pvalue(calibration: Sequence[Scalar], score: Scalar) -> Fraction:
    """Upper rank among the calibration and test scores, divided by sample size."""
    test = _rational(score)
    return Fraction(1 + sum(_rational(v) >= test for v in calibration), 1 + len(calibration))


def cutoff(calibration: Sequence[Scalar], k: int) -> Fraction:
    """Largest accepted regret at rejection threshold k/(len(calibration)+1)."""
    values = sorted(map(_rational, calibration), reverse=True)
    if not 1 <= k <= len(values) or values[-1] < 0:
        raise ValueError("require nonnegative regrets and an interior rank threshold")
    return values[k-1]


def feasible(c: Matrix, penalty: Scalar, epsilon: Scalar,
             allowed: Sequence[Iterable[int]]) -> bool:
    """Does some history of regret at most epsilon obey every label mask?"""
    eps = _rational(epsilon)
    if eps < 0 or len(allowed) != len(c):
        raise ValueError("require a nonnegative tolerance and a mask for every slot")
    base = fit(c, penalty).optimum
    mask = tuple(map(frozenset, allowed))
    other = tuple(tuple(v if a in ok else v + eps + 1 for a, v in enumerate(row))
                  for row, ok in zip(c, mask))
    return fit(other, penalty).optimum <= base + eps


@dataclass(frozen=True)
class Localization:
    labels: tuple[int, ...]
    positions: tuple[frozenset[int], ...]
    estimates: tuple[int, ...]


def localize(calls: Sequence[int], e: int, q: int) -> Localization | None:
    """All possible jump positions per index for labels in range(q).

    At most e calls may be wrong. Every run must have length at least 2e+1.
    Return None exactly when the constraints are infeasible. The estimates
    have absolute error at most e on every compatible history. Feasible
    positions at different indices can be dependent.
    """
    if not calls or q < 1 or e < 0 or any(a not in range(q) for a in calls):
        raise ValueError("require a nonempty call string, valid labels and e >= 0")
    r = 2*e + 1
    if r > len(calls):
        return None
    # A state records label, final run length capped at r, jumps and spent errors.
    State = tuple[int, int, int, int]
    states = {(a, 1, 0, int(a != calls[0])) for a in range(q)
              if (a != calls[0]) <= e}
    incoming: list[dict[State, list[State]]] = []
    for x in calls[1:]:
        links: dict[State, list[State]] = {}
        for parent in states:
            b, length, jumps, spent = parent
            for a in range(q) if length == r else (b,):
                used = spent + (a != x)
                if used <= e:
                    run = 1 if a != b else min(length + 1, r)
                    state = (a, run, jumps + (a != b), used)
                    links.setdefault(state, []).append(parent)
        incoming.append(links)
        states = set(links)
    live = {state for state in states if state[1] == r}
    if not live:
        return None
    sizes = {state[2] for state in live}
    if len(sizes) != 1:
        raise ArithmeticError("multiple compatible jump counts")
    count = sizes.pop()
    positions = [set() for _ in range(count)]
    labels = [set() for _ in range(count + 1)]
    for i in range(len(calls)-1, 0, -1):
        previous = set()
        for child in live:
            a, _, j, _ = child
            for parent in incoming[i-1][child]:
                if parent[0] != a:
                    positions[j-1].add(i)
                    labels[j].add(a)
                previous.add(parent)
        live = previous
    labels[0].update(state[0] for state in live)
    if any(len(group) != 1 for group in labels):
        raise ArithmeticError("multiple compatible label orders")
    return Localization(tuple(group.pop() for group in labels),
                        tuple(map(frozenset, positions)),
                        tuple(max(group)-e for group in positions))


def code(k: int, path: Sequence[int]) -> str:
    """The equal length tile construction for a binary history."""
    if k <= 0 or any(a not in (0, 1) for a in path):
        raise ValueError("require positive k and binary labels")
    flank = "C"*k + "A"*k + "C"*(k-1)
    tail = "C" + "A"*k + "C"*k
    return flank + "".join("C" + "A"*(k+a) + "C"*k + "A"*(k+1-a) + "C"*(k-1)
                           for a in path) + tail


def templates(bound: int, word_length: int = 1) -> tuple[str, str]:
    """Template pair for the selected word length and global bound."""
    k = word_length
    if not 1 <= k <= bound:
        raise ValueError("require a positive word length at most the bound")
    return ("C"*k + "A"*bound + "C"*k,
            "C"*k + "A"*(bound+1) + "C"*(k-1))


def windows(bound: int, string: str, word_length: int = 1) -> tuple[str, ...]:
    """Read the local blocks at the specified tile coordinates."""
    k = word_length
    if not 1 <= k <= bound:
        raise ValueError("require a positive word length at most the bound")
    m, remainder = divmod(len(string) - 5*bound, 4*bound + 1)
    if m < 0 or remainder:
        raise ValueError("incompatible string length or bound")
    starts = (3*bound-k + i*(4*bound+1) for i in range(m))
    return tuple(string[p:p+bound+2*k] for p in starts)


def readout(bound: int, string: str, word_length: int = 1) -> tuple[int, ...]:
    """A zero mean for the repeated C word calls label one."""
    blocks = windows(bound, string, word_length)
    return tuple(int(feature(w, "C"*word_length)[0] == 0) for w in blocks)
