"""Certified necessary conditions on Towering prune and regraft subsets."""

from fractions import Fraction


class PendantBudget:
    """Exact rational arithmetic with a supplied feasible squared upper bound.

    The mappings contain the taxa present at each endpoint. An omitted label
    has pendant length zero. Supply extra labels in the universe explicitly.
    An optional BHV callback must return a valid squared lower bound for the
    two radially projected endpoint trees on the specified retained set.
    """

    def __init__(self, first, second, upper_squared, *, universe=()):
        self.labels = sorted(set(first) | set(second) | set(universe))
        self.shared = set(first) & set(second)
        self.upper_squared = Fraction(upper_squared)
        self.base = {}
        self.penalty = {}
        for label in self.labels:
            a = Fraction(first.get(label, 0))
            b = Fraction(second.get(label, 0))
            if a < 0 or b < 0:
                raise ValueError("pendant lengths must be nonnegative")
            self.base[label] = (a - b) ** 2
            self.penalty[label] = 4 * a * b
        self.slack = self.upper_squared - sum(self.base.values())
        if self.slack < 0:
            raise ValueError("the upper bound is below the pendant lower bound")

    def union_budget(self, used):
        """Remaining slack after charging each leaf in the union once."""
        return self.slack - sum(self.penalty[label] for label in set(used))

    def cardinality(self):
        """Upper bound on how many distinct taxa can participate in leaf moves."""
        total = Fraction(0)
        for index, weight in enumerate(sorted(self.penalty.values())):
            total += weight
            if total > self.slack:
                return index
        return len(self.labels)

    def prefix_possible(self, used, retained_squared=None):
        """Return False only if every possible continuation exceeds the incumbent."""
        used = set(used)
        remaining = self.union_budget(used)
        if remaining < 0:
            return False
        if retained_squared is None:
            return True
        kept = frozenset(label for label in self.shared - used if self.penalty[label] > remaining)
        return self.projected_possible(used, kept, retained_squared)

    def complete_possible(self, used, retained_squared=None):
        """Filter a schedule with this exact union before geometric optimization."""
        used = set(used)
        if self.union_budget(used) < 0:
            return False
        if retained_squared is None:
            return True
        return self.projected_possible(used, frozenset(self.shared - used), retained_squared)

    def projected_possible(self, used, kept, retained_squared):
        if len(kept) < 3:
            return True
        outside = set(self.labels) - kept
        bound = (retained_squared(kept) + sum(self.base[label] for label in outside)
                 + sum(self.penalty[label] for label in used))
        return bound <= self.upper_squared

    def feasible_unions(self):
        """Enumerate budget-admissible unions with no supersets of failed prefixes."""
        stack = [(0, frozenset(), self.slack)]
        while stack:
            start, used, remaining = stack.pop()
            yield used
            for index in range(len(self.labels) - 1, start - 1, -1):
                label = self.labels[index]
                after = remaining - self.penalty[label]
                if after >= 0:
                    stack.append((index + 1, used | {label}, after))


def single_prune_squared(first_collapse_norm, second_collapse_norm, lower_bhv_squared):
    """Source's Theorem 3 formula for a singleton prune-and-regraft."""
    return (first_collapse_norm + second_collapse_norm)**2 + lower_bhv_squared


def certified_singleton(first, second, direct_squared, singletons_squared):
    """Return the exact minimum in the one-leaf budget regime, or None.

    Endpoints must be in the full common leaf-set level. Scores may be exact
    rationals. Omitted scores are permitted when the budget excludes that leaf.
    """
    if set(first) != set(second) or len(first) < 4 or set(singletons_squared) - set(first):
        raise ValueError("expected full common endpoints and singleton scores on their labels")
    upper = min((direct_squared, *singletons_squared.values()))
    budget = PendantBudget(first, second, upper)
    if budget.cardinality() > 1:
        return None
    for label, penalty in budget.penalty.items():
        if penalty <= budget.slack and label not in singletons_squared:
            return None
    return upper
