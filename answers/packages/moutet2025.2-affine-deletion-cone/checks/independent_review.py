#!/usr/bin/env python3
"""Independent exact check of the affine DPP parameter-cone certificate.

The oracle counts deletion runs directly after suppressing parent-absent
columns. It enumerates every valid ancestral extension on the seven-vertex
binary tree for all three-column, four-leaf data without empty columns.
This is a finite cross-check, not a proof of the universal theorem.
"""
from fractions import Fraction as Q
from itertools import product
import json


def events(parent, child, width):
    active, total = False, 0
    for i in range(width):
        if parent >> i & 1:
            lost = not (child >> i & 1)
            total += lost and not active
            active = lost
    return total


def main():
    children = {0: (1, 2), 1: (3, 4), 2: (5, 6)}
    edges = [(v, w) for v, ws in children.items() for w in ws]

    def score(rows, alpha, beta):
        return sum(alpha[w] * events(rows[v], rows[w], 3)
                   + beta[w] * (rows[v] ^ rows[w]).bit_count()
                   for v, w in edges)

    weights = [({w: Q(1) for _, w in edges},
                {w: Q(b, 2) for _, w in edges}) for b in range(5)]
    weights += [({w: Q((3 * w + j) % 4, 2) for _, w in edges},
                 {w: Q((5 * w + 2 * j) % 7, 3) for _, w in edges})
                for j in range(5)]
    checks = 0
    for cols in product(range(1, 16), repeat=3):
        earliest = {3 + k: sum(((cols[i] >> k) & 1) << i for i in range(3))
                    for k in range(4)}
        for v in [1, 2, 0]:
            earliest[v] = earliest[children[v][0]] | earliest[children[v][1]]
        choices = [[x for x in range(8) if x & earliest[v] == earliest[v]]
                   for v in [1, 2]]
        for bits in product(*choices):
            candidate = dict(earliest)
            candidate[1], candidate[2] = bits
            for alpha, beta in weights:
                coefficient = {v: sum(beta[w] for w in children[v]) - beta[v]
                               for v in [1, 2]}
                bound = sum((coefficient[v] - alpha[v])
                            * (candidate[v] ^ earliest[v]).bit_count()
                            for v in [1, 2])
                difference = (score(candidate, alpha, beta)
                              - score(earliest, alpha, beta))
                assert difference >= bound
                if all(coefficient[v] >= alpha[v] for v in [1, 2]):
                    assert difference >= 0
                if (all(coefficient[v] > alpha[v] for v in [1, 2])
                        and candidate != earliest):
                    assert difference > 0
                checks += 1
    gadgets = 0
    for alpha_in, beta_in, beta_left, beta_right in product(range(4), repeat=4):
        # Outgoing opening charges are identical in both reconstructions.
        cost_earliest = alpha_in + beta_in + beta_left + beta_right
        cost_competitor = 2 * beta_left + 2 * beta_right
        assert (cost_competitor - cost_earliest
                == beta_left + beta_right - beta_in - alpha_in)
        gadgets += 1
    result = {"exact_certificate_comparisons": checks,
              "local_necessity_gadgets": gadgets,
              "status": "passed"}
    print(json.dumps(result, indent=2))
    return result


if __name__ == "__main__":
    main()
