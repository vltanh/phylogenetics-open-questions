"""Check exact PIP column restriction, traceback law and weighted flow."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import factorial, prod
from random import Random

from alignment import Extension

STATES = "-ab"


def column_intensities(edges, leaves):
    """Binary symmetric PIP with lambda/mu=1, substitution flip rate mu/2.

    Each triple stores an oriented edge and its rational survival exp(-mu*t).
    Conditional on survival, the two-state substitution fidelity is also
    exp(-mu*t). Choose leaf 0 as root; its observed symbol is recorded too.
    """
    children = {node: [] for node in {0, *(v for _, v, _ in edges)}}
    for parent, child, survival in edges:
        children[parent].append((child, survival))

    @cache
    def below(node):
        return ({node} if node in leaves else set()).union(
            *(below(child) for child, _ in children[node])
        )

    values = {}
    for c in product(STATES, repeat=len(leaves)):
        support = {node for node, char in zip(leaves, c) if char != "-"}
        if not support:
            continue
        observed = dict(zip(leaves, c))

        @cache
        def likelihood(node, state):
            if node in observed and observed[node] != state:
                return F(0)
            child_terms = []
            for child, survival in children[node]:
                if state == "-":
                    child_terms.append(likelihood(child, "-"))
                else:
                    child_terms.append(
                        (1 - survival) * likelihood(child, "-")
                        + survival * (1 + survival) / 2 * likelihood(child, state)
                        + survival * (1 - survival) / 2 * likelihood(
                            child, "b" if state == "a" else "a"
                        )
                    )
            return prod(child_terms, start=F(1))

        sources = [(0, F(1))] + [(child, 1 - s) for _, child, s in edges]
        values["".join(c)] = sum(
            (mass * (likelihood(node, "a") + likelihood(node, "b")) / 2
             for node, mass in sources if support <= below(node)),
            F(0),
        )
    return values


def all_alignments(rows):
    """Enumerate by nonempty support subsets across all rows at once."""
    k = len(rows)
    if not any(rows):
        yield ()
        return
    for support in range(1, 1 << k):
        first = []
        rest = []
        for i, row in enumerate(rows):
            if support & (1 << i):
                if not row:
                    break
                first.append(row[0])
                rest.append(row[1:])
            else:
                first.append("-")
                rest.append(row)
        else:
            for tail in all_alignments(tuple(rest)):
                yield ("".join(first),) + tail


def parent(alignment):
    return tuple(c[:-1] for c in alignment if set(c[:-1]) != {"-"})


def mass(alignment, weights):
    return prod((weights[c] for c in alignment), start=F(1)) / factorial(len(alignment))


def traceback_probabilities(dp):
    def walk(state, probability, suffix):
        if state == (0, 0, 0):
            yield suffix, probability
        else:
            for prev, col, weight in dp.predecessors(state):
                yield from walk(prev, probability * weight / dp.table[state], (col,) + suffix)

    for state, weight in dp.endpoints:
        if weight:
            yield from walk(state, weight / dp.normalizer, ())


def exact_checks():
    initial = ((0, 3, F(1, 2)), (3, 1, F(1, 3)), (3, 2, F(1, 4)))
    old_weights = column_intensities(initial, (0, 1, 2))
    fixtures = [
        ((0, 4, F(3, 4)), (4, 3, F(2, 3)), *initial[1:], (4, 5, F(2, 5))),
        (initial[0], (3, 4, F(1, 2)), (4, 1, F(2, 3)), initial[2], (4, 5, F(3, 7))),
        (*initial[:2], (3, 4, F(1, 2)), (4, 2, F(1, 2)), (4, 5, F(4, 9))),
    ]
    output_count = 0
    for attachment_index, edges in enumerate(fixtures, 1):
        new_weights = column_intensities(edges, (0, 1, 2, 5))
        for col, weight in old_weights.items():
            assert sum(new_weights[col + x] for x in STATES) == weight
        assert all(weight > 0 for weight in new_weights.values())
        for rows in (("aa", "b", "a", "ab"), ("a", "", "bb", ""), ("", "", "", ""),
                     ("", "", "", "aa"), ("a", "b", "a", "b")):
            flat = tuple(all_alignments(rows))
            for old in all_alignments(rows[:-1]):
                target = {a: mass(a, new_weights) for a in flat if parent(a) == old}
                dp = Extension(old, rows[-1], len(rows) - 1, new_weights.__getitem__)
                assert dp.normalizer == sum(target.values())
                law = dict(traceback_probabilities(dp))
                assert law == {a: value / dp.normalizer for a, value in target.items()}
                rng = Random(100 + output_count)
                assert dp.draw(rng) in target
                # Positive discrete attachment weights. Both sides omit the
                # same exp(-Lambda_new); exp(-Lambda_old) cancels in the ratio.
                old_prior, q_tree = F(2, 7), F(attachment_index, 6)
                new_prior = F(4 - attachment_index, 6)
                old_mass = mass(old, old_weights)
                weight = new_prior * dp.normalizer / (old_prior * q_tree * old_mass)
                for alignment, probability in law.items():
                    assert old_prior * old_mass * q_tree * probability * weight == (
                        new_prior * target[alignment]
                    )
                output_count += len(target)
    print(f"All 78 column restrictions and {output_count} exact joint flow entries passed.")


if __name__ == "__main__":
    exact_checks()
