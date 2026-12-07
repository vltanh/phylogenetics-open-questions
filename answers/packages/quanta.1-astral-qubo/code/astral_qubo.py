"""Exact ASTRAL-style rooted cluster production QUBO and sample repair."""
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations


def rooted_masks(universe, outgroup, splits):
    """Orient each allowed bipartition away from the fixed outgroup taxon."""
    root = universe ^ outgroup
    if outgroup.bit_count() != 1 or not outgroup & universe:
        raise ValueError("The outgroup must be a singleton taxon.")
    result = {root}
    result.update(1 << i for i in range(root.bit_length()) if root & (1 << i))
    for split in splits:
        if split == 0 or split == universe or split & ~universe:
            raise ValueError("Each split needs two nonempty sides within the taxa.")
        result.add(universe ^ split if split & outgroup else split)
    return result


@dataclass(frozen=True)
class Rule:
    parent: int
    left: int
    right: int
    score: Fraction


class Grammar:
    def __init__(self, universe, outgroup, splits, quartets):
        self.universe = universe
        self.outgroup = outgroup
        self.root = universe ^ outgroup
        if universe.bit_count() < 3:
            raise ValueError("At least three species are required.")
        masks = rooted_masks(universe, outgroup, splits)
        self.order = sorted(masks, key=lambda mask: (mask.bit_count(), mask))
        self.rules = []
        self.by_parent = defaultdict(list)
        self.incidence = defaultdict(list)
        self.records = []
        for (a, b), weight in quartets:
            if not (a.bit_count() == b.bit_count() == 2 and a & b == 0 and not (a | b) & ~universe):
                raise ValueError("A resolved quartet has two disjoint taxon pairs.")
            weight = Fraction(weight)
            if weight < 0:
                raise ValueError("Use nonnegative quartet support.")
            self.records.append((a, b, weight))
        self.upper = {
            c: sum(w * (0, 0, 1, 2, 2)[(c & (a | b)).bit_count()] for a, b, w in self.records)
            for c in self.order
        }

        # Generate the raw productive rule table in increasing parent size.
        raw = defaultdict(list)
        productive = {c for c in self.order if c.bit_count() == 1}
        for a, b in combinations(self.order, 2):
            if a & b == 0 and a | b in masks:
                raw[a | b].append((a, b))
        for c in self.order:
            raw[c] = [(a, b) for a, b in raw[c] if a in productive and b in productive]
            if raw[c]:
                productive.add(c)
        active = {self.root}
        for c in reversed(self.order):
            if c in active:
                active.update(child for ab in raw[c] for child in ab)
        for c in self.order:
            if c not in active:
                continue
            for a, b in raw[c]:
                tip_score = self.tripartition_score(a, b, universe ^ c)
                self._add_rule(Rule(c, a, b, tip_score))

    def tripartition_score(self, a, b, c):
        groups = (a, b, c)
        answer = 0
        for same, other, w in self.records:
            for inner, outer in ((same, other), (other, same)):
                if any(
                    (inner & part) == inner
                    and (outer & groups[(j+1) % 3]) and (outer & groups[(j+2) % 3])
                    for j, part in enumerate(groups)
                ):
                    answer += w
        return answer

    def _add_rule(self, rule):
        i = len(self.rules)
        self.rules.append(rule)
        self.by_parent[rule.parent].append(i)
        self.incidence[rule.parent].append((i, 1))
        for child in (rule.left, rule.right):
            if child.bit_count() > 1:
                self.incidence[child].append((i, -1))

    def flow(self, bits):
        if len(bits) != len(self.rules) or any(b not in (0, 1) for b in bits):
            raise ValueError("Rule selection must be a binary vector.")
        return {
            c: sum(sign * bits[i] for i, sign in self.incidence.get(c, ())) - (c == self.root)
            for c in self.order if c.bit_count() > 1
        }

    def tree(self, bits):
        """Decode a conservation-feasible vector into a nested rooted tree."""
        if any(self.flow(bits).values()):
            return None
        chosen = {rule.parent: rule for i, rule in enumerate(self.rules) if bits[i]}

        def visit(c):
            if c.bit_count() == 1:
                return c
            rule = chosen[c]
            return visit(rule.left), visit(rule.right)

        return visit(self.root)

    def best(self, sample=None):
        """Exact score optimum or nearest feasible sample repair with score tie-break."""
        if sample is not None:
            self.flow(sample)
        value = {}
        selected = {}
        for c in self.order:
            if c.bit_count() == 1:
                value[c] = (0, 0)
                continue
            for i in self.by_parent.get(c, ()):
                rule = self.rules[i]
                if rule.left not in value or rule.right not in value:
                    continue
                lpair, rpair = value[rule.left], value[rule.right]
                match = 0 if sample is None else 2 * sample[i] - 1
                candidate = (lpair[0] + rpair[0] + match, lpair[1] + rpair[1] + rule.score)
                if c not in value or candidate > value[c]:
                    value[c] = candidate
                    selected[c] = i
        if self.root not in value:
            return None
        bits = [0] * len(self.rules)
        pending = [self.root]
        while pending:
            c = pending.pop()
            if c in selected:
                i = selected[c]
                bits[i] = 1
                rule = self.rules[i]
                pending += [rule.left, rule.right]
        return tuple(bits)

    def score(self, bits):
        return sum(rule.score * bit for rule, bit in zip(self.rules, bits, strict=True))

    def qubo(self, incumbent, epsilon=1):
        """Return coefficients, constant and exact penalty for this feasible incumbent."""
        if any(self.flow(incumbent).values()):
            raise ValueError("The incumbent must be feasible.")
        epsilon = Fraction(epsilon)
        if epsilon <= 0:
            raise ValueError("The penalty margin must be strictly positive.")
        penalty = self.upper[self.root] - self.score(incumbent) + epsilon
        diagonal = {}
        interactions = defaultdict(Fraction)
        for i, rule in enumerate(self.rules):
            slack = self.upper[rule.parent] - self.upper[rule.left] - self.upper[rule.right] - rule.score
            if slack < 0:
                raise AssertionError("Invalid tripartition upper potential.")
            diagonal[i] = slack
        for c, terms in self.incidence.items():
            target = int(c == self.root)
            for i, sign in terms:
                diagonal[i] += penalty * (1 - 2 * target * sign)
            for (i, x), (j, y) in combinations(terms, 2):
                interactions[min(i, j), max(i, j)] += 2 * penalty * x * y
        coefficients = {(i, i): w for i, w in diagonal.items()}
        coefficients.update({uv: w for uv, w in interactions.items() if w})
        return coefficients, penalty, penalty


def energy(coefficients, offset, bits):
    return offset + sum(w * bits[i] * bits[j] for (i, j), w in coefficients.items())
