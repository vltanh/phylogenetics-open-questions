"""A quadratic-taxon completion of an incomplete quartet-consistency instance."""

from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from itertools import combinations
from math import comb
from pathlib import Path
import json


def canonical_pair(left, right):
    return min(tuple(sorted(left)), tuple(sorted(right)))


@dataclass(frozen=True)
class QuartetCompletion:
    taxa: int
    given: dict
    scaffold: int

    @property
    def copies(self):
        return self.taxa * 3

    @property
    def size(self):
        return self.copies + self.scaffold

    @property
    def budget(self):
        return 18 * self.scaffold * comb(self.taxa, 3) + 54 * (comb(self.taxa, 4) - len(self.given))

    def quartet(self, labels):
        """Return the canonical first pair for four sorted constructed labels."""
        copies = tuple(x for x in labels if x < self.copies)
        scaffold = tuple(x for x in labels if x >= self.copies)
        count = len(copies)
        if count == 0:
            return tuple(scaffold[:2])
        if count == 1:
            return canonical_pair((copies[0], scaffold[0]), scaffold[1:])
        if count == 2:
            return canonical_pair(copies, scaffold)
        groups = tuple(x // 3 for x in copies)
        repetitions = Counter(groups)
        if len(repetitions) < count:
            repeated = next(a for a, multiplicity in repetitions.items() if multiplicity >= 2)
            chosen = tuple(x for x in copies if x // 3 == repeated)[:2]
            rest = tuple(x for x in labels if x not in chosen)
            return canonical_pair(chosen, rest)
        if count == 3:
            designated = copies[(scaffold[0] - self.copies) % 3]
            return canonical_pair((scaffold[0], designated), tuple(x for x in copies if x != designated))
        if groups in self.given:
            side = tuple(x for x in copies if x // 3 in self.given[groups])
            return canonical_pair(side, tuple(x for x in copies if x not in side))
        # On every unspecified original four-set the three colors occur equally often.
        choice = 1 + sum(x % 3 for x in copies) % 3
        return canonical_pair((copies[0], copies[choice]), tuple(copies[i] for i in range(1, 4) if i != choice))

    def stream(self):
        for q in combinations(range(self.size), 4):
            first = self.quartet(q)
            yield first + tuple(x for x in q if x not in first)


def scaffold_size(taxa):
    other = 3 * (taxa - 1)
    doubled = max(((s - 1) * (3 * other - 2 * s - 2) for s in range(1, other + 1)), default=0)
    barrier = max(3 * (3 * taxa - 2), doubled // 2)
    return 3 * (barrier // 3 + 1)


def prepare(labels, constraints):
    if len(set(labels)) != len(labels):
        raise ValueError("Original taxon labels must be distinct")
    by_name = {name: i for i, name in enumerate(labels)}
    given = {}
    conflict = False
    for names in constraints:
        a, b, c, d = (by_name[x] for x in names)
        q = tuple(sorted((a, b, c, d)))
        if len(set(q)) != 4:
            raise ValueError("Every constraint needs four distinct original taxa")
        side = canonical_pair((a, b), (c, d))
        if q in given and given[q] != side:
            conflict = True
        given[q] = side
    return (None if conflict else QuartetCompletion(len(labels), given, scaffold_size(len(labels))))


def monotone_nae(clauses):
    """Convert exact-three-literal SAT to a linear-size monotone NAE instance."""
    if any(len(clause) != 3 or any(type(x) is not int or x == 0 for x in clause)
           or len({abs(x) for x in clause}) != 3 for clause in clauses):
        raise ValueError("Each SAT clause needs three distinct nonzero integer variables")
    originals = sorted({abs(x) for clause in clauses for x in clause})
    identifiers = {x: i for i, x in enumerate(originals)}
    zero = len(identifiers)
    names = tuple(range(zero + len(clauses) + 1))
    constraints = []

    def literal(x):
        return 2 * identifiers[abs(x)] + int(x < 0)

    for j, (a, b, c) in enumerate(clauses, 1):
        aux = 2 * (zero + j)
        constraints.append((literal(a), literal(b), aux))
        constraints.append((aux + 1, literal(c), 2 * zero))

    available = 2 * len(names)
    for x in names:
        pos, neg = 2 * x, 2 * x + 1
        line_points = {1: pos, 2: available, 3: available + 1}
        line_points.update({i: available + i - 2 for i in range(4, 8)})
        available += 6
        for a, b, c in combinations(range(1, 8), 3):
            if a ^ b ^ c == 0 and (a, b, c) != (1, 2, 3):
                constraints.append((line_points[a], line_points[b], line_points[c]))
        constraints.append((neg, line_points[2], line_points[3]))
    return available, constraints


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--stream", action="store_true", help="append the full quartet table as JSON lines")
    parser.add_argument("--monotone-nae", action="store_true", help="start from an exact-three-literal SAT input")
    args = parser.parse_args()
    try:
        raw = json.loads(args.input.read_text())
        if args.monotone_nae:
            n, clauses = monotone_nae(raw["clauses"])
            print(json.dumps({"vertices": n, "triples": clauses}))
            return
        completion = prepare(raw["taxa"], raw["quartets"])
        if completion is None:
            # An inconsistent complete table on five taxa, at budget zero.
            rows = ((0, 1, 2, 3), (0, 1, 2, 4), (0, 3, 1, 4), (0, 2, 3, 4), (1, 3, 2, 4))
            print(json.dumps({"taxa": 5, "budget": 0, "quartets": len(rows), "conflicting_input": True}))
        else:
            rows = completion.stream()
            print(json.dumps({"taxa": completion.size, "budget": completion.budget,
                              "quartets": comb(completion.size, 4),
                              "scaffold": completion.scaffold, "conflicting_input": False}))
        if args.stream:
            for quartet in rows:
                print(json.dumps(quartet))
    except (OSError, ValueError, KeyError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
