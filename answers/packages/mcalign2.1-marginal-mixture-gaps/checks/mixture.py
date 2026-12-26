"""Exact forward and alignment-MAP scores for mixtures in the MCALIGN2 topology."""

import argparse
from collections import deque
from dataclasses import dataclass
from fractions import Fraction as F
import json
from pathlib import Path


@dataclass(frozen=True)
class GapLaw:
    head: tuple
    tail: tuple  # (unconditional mixture mass, continuation probability)

    def valid(self):
        return (
            all(a >= 0 for a in self.head)
            and all(a >= 0 and 0 <= r < 1 for a, r in self.tail)
            and sum(self.head) + sum(a for a, _ in self.tail) == 1
        )

    def tables(self, length, survive):
        first = len(self.head) + 1
        end, ongoing = [F(0)], [F(1)]
        survival = F(1)
        remaining = F(1)
        active = [a for a, _ in self.tail]
        for k in range(1, length + 1):
            survival *= survive
            if k < first:
                weight = self.head[k - 1]
            else:
                weight = sum(v * (1 - r) for v, (_, r) in zip(active, self.tail))
                active = [v * r for v, (_, r) in zip(active, self.tail)]
            end.append(survival * weight)
            ongoing.append(survival * remaining)
            remaining -= weight
        return end, ongoing


@dataclass(frozen=True)
class Model:
    # Match probabilities after dividing by the per-sequence background factors.
    matches: dict
    open_x: F
    open_y: F
    hazard: F
    law_x: GapLaw
    law_y: GapLaw


class TailEnvelope:
    """Sweep starts in order for a positive log-convex duration weight."""
    def __init__(self, weights, first):
        self.weights = weights
        self.first = first
        self.segments = deque()

    def at(self, end, start_weight):
        limit = len(self.weights) - 1
        new_start = end - self.first
        while self.segments and self.segments[0][1] < end:
            self.segments.popleft()
        if self.segments and self.segments[0][0] < end:
            _, b, start, weight = self.segments[0]
            self.segments[0] = end, b, start, weight

        if start_weight:
            won_until = end - 1
            while self.segments:
                left, right, old_start, old_weight = self.segments[0]

                def wins(k):
                    return (start_weight * self.weights[k - new_start]
                            > old_weight * self.weights[k - old_start])

                if wins(right):
                    won_until = right
                    self.segments.popleft()
                    continue
                if wins(left):
                    a, b = left, right
                    while a + 1 < b:
                        mid = (a + b) // 2
                        if wins(mid):
                            a = mid
                        else:
                            b = mid
                    won_until = a
                    self.segments[0] = a + 1, right, old_start, old_weight
                break
            if not self.segments:
                won_until = limit
            if won_until >= end:
                self.segments.appendleft((end, won_until, new_start, start_weight))

        if not self.segments:
            return F(0), 0
        _, _, start, weight = self.segments[0]
        return weight * self.weights[end - start], start


class LineTracker:
    def __init__(self, law, weights, survive, forward):
        self.weights = weights
        self.first = len(law.head) + 1
        self.finite_end = self.first
        self.forward = forward
        self.tail = ()
        self.state = []
        self.envelope = None
        if any(a > 0 and r > 0 for a, r in law.tail):
            if forward:
                self.tail = tuple((a * (1 - r) * survive ** self.first, r * survive)
                                  for a, r in law.tail)
                self.state = [F(0)] * len(law.tail)
            else:
                self.envelope = TailEnvelope(weights, self.first)
        elif law.tail:
            # These components put all their mass at the first tail length.
            self.finite_end += 1

    def read(self, end, prefix):
        direct = [(prefix(end - k) * self.weights[k], end - k)
                  for k in range(1, min(self.finite_end, end + 1))]
        if self.forward:
            if self.tail and end >= self.first:
                start = prefix(end - self.first)
                self.state = [base * start + stay * current
                              for (base, stay), current in zip(self.tail, self.state)]
            return sum(value for value, _ in direct) + sum(self.state), 0
        tail = ((F(0), 0) if self.envelope is None else self.envelope.at(
            end, prefix(end - self.first) if end >= self.first else F(0)
        ))
        # Oldest start wins a tie, including ties with the finite head.
        return max([tail, *direct], key=lambda pair: (pair[0], -pair[1]))


def align(x, y, model, *, forward=False):
    """Score the observed pair, returning an empty trace if it has zero support."""
    if (not 0 < model.hazard < 1 or min(model.open_x, model.open_y) < 0
            or model.open_x + model.open_y > 1
            or not model.law_x.valid() or not model.law_y.valid()
            or any(s < 0 for s in model.matches.values())):
        raise ValueError("invalid model probabilities")
    n, m = len(x), len(y)
    survive = 1 - model.hazard
    m_to_m = 1 - model.open_x - model.open_y
    gx, sx = model.law_x.tables(n, survive)
    gy, sy = model.law_y.tables(m, survive)
    table = [[F(0)] * (m + 1) for _ in range(n + 1)]
    trace = {} if not forward else None
    table[0][0] = F(1)
    vertical = [LineTracker(model.law_x, gx, survive, forward) for _ in range(m)]
    for i in range(1, n + 1):
        horizontal = LineTracker(model.law_y, gy, survive, forward)
        for j in range(1, m + 1):
            score_x, from_x = vertical[j - 1].read(i - 1, lambda u: table[u][j - 1])
            score_y, from_y = horizontal.read(j - 1, lambda v: table[i - 1][v])
            candidates = [
                (m_to_m * table[i - 1][j - 1], (i - 1, j - 1), "", 0),
                (model.open_x * score_x, (from_x, j - 1), "X", i - 1 - from_x),
                (model.open_y * score_y, (i - 1, from_y), "Y", j - 1 - from_y),
            ]
            if forward:
                value = sum(value for value, _, _, _ in candidates)
            else:
                value, previous, gap, length = max(candidates, key=lambda row: row[0])
                trace[i, j] = previous, gap, length
            table[i][j] = survive * model.matches[x[i - 1], y[j - 1]] * value

    finishes = [(table[n][m], (n, m), "", 0)]
    finishes.extend((model.open_x * table[n - k][m] * sx[k], (n - k, m), "X", k)
                    for k in range(1, n + 1))
    finishes.extend((model.open_y * table[n][m - k] * sy[k], (n, m - k), "Y", k)
                    for k in range(1, m + 1))
    if forward:
        return model.hazard * sum(value for value, _, _, _ in finishes)
    value, point, final_gap, length = max(finishes, key=lambda row: row[0])
    if not value:
        return F(0), ""
    steps = [final_gap * length]
    while point != (0, 0):
        point, gap, length = trace[point]
        steps.append(gap * length + "M")
    return model.hazard * value, "".join(reversed(steps))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    data = json.loads(args.input.read_text(), parse_float=F)
    def make_law(name):
        part = data[name]
        return GapLaw(tuple(map(F, part["head"])), tuple(tuple(map(F, t)) for t in part["tail"]))
    match = {(a, b): F(data["same"] if a == b else data["different"])
             for a in set(data["x"]) for b in set(data["y"])}
    model = Model(match, F(data["open_x"]), F(data["open_y"]), F(data["end"]),
                  make_law("gap_x"), make_law("gap_y"))
    best, path = align(data["x"], data["y"], model)
    total = align(data["x"], data["y"], model, forward=True)
    print(json.dumps({"map_weight": str(best), "path": path, "forward_weight": str(total)},
                     indent=2))


if __name__ == "__main__":
    main()
