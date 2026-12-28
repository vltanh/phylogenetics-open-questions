"""Exact-rational implementation of floored Viterbi lookup for fixed query windows."""

from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class EditFactors:
    substitution: Fraction
    deletion: Fraction
    insertion: Fraction

    @classmethod
    def channel(cls, alphabet_size, insertion, deletion, substitution):
        match = (1 - insertion - deletion) * (1 - substitution)
        return cls(substitution / ((alphabet_size - 1) * (1 - substitution)),
                   deletion, insertion / (alphabet_size * match))


class EditLookup:
    def __init__(self, alphabet, floor, factors, postings):
        self.alphabet = tuple(alphabet)
        self.floor = floor
        self.factors = factors
        self.postings = postings
        rho = max(factors.substitution, factors.deletion, factors.insertion)
        if not 0 < floor < 1 or not 0 <= rho < 1:
            raise ValueError("Expected a positive floor below one and edit weights below one")
        if min(factors.substitution, factors.deletion, factors.insertion) < 0:
            raise ValueError("Edit weights must be nonnegative")
        radius = 0
        bound = Fraction(1)
        while bound * rho > floor:
            bound *= rho
            radius += 1
        self.radius = radius

    def keys(self, query):
        """Generate inverse monotone traces, retaining their best weight per key."""
        candidates = {}
        stack = [(0, "", 0, Fraction(1))]
        while stack:
            position, word, edits, weight = stack.pop()
            if weight <= self.floor:
                continue
            query_finished = position == len(query)
            if query_finished:
                if word:
                    candidates[word] = max(candidates.get(word, 0), weight)
            else:
                symbol = query[position]
                stack.append((position + 1, word + symbol, edits, weight))
            if edits == self.radius:
                continue
            for symbol in self.alphabet:
                stack.append((position, word + symbol, edits + 1,
                              weight * self.factors.deletion))
            if query_finished:
                continue
            stack.append((position + 1, word, edits + 1, weight * self.factors.insertion))
            for symbol in self.alphabet:
                if symbol != query[position]:
                    stack.append((position + 1, word + symbol, edits + 1,
                                  weight * self.factors.substitution))
        return candidates

    def scores(self, query):
        """Return scores strictly above the floor. Omitted branches score the floor."""
        result = {}
        for word, weight in self.keys(query).items():
            for branch, score in self.postings.get(word, ()):
                updated = score * weight
                if updated > result.get(branch, self.floor):
                    result[branch] = updated
        return result

    def read_products(self, read, k, branches):
        """Products equivalent to exponentiating k times the paper's read score."""
        result = {branch: Fraction(1) for branch in branches}
        for i in range(len(read) - k + 1):
            scores = self.scores(read[i:i + k])
            for branch in branches:
                result[branch] *= scores.get(branch, self.floor)
        return result
