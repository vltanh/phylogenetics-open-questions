"""Evaluate the sharp marginal-only failure probability by a linear-size LP.

Input uses the same nested weighted-tree format as safety_radius.py. Supply
upper bounds on edge change probabilities in place of the costs. SciPy/HiGHS
computes a numerical value of the exact LP proved in the manuscript.
"""
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def worst_failure(tree, *, exclusion=False):
    if tree is None:
        return 0.0

    # Variable 0 is the dual price of the total-mass constraint.
    objective = [1.0]
    rows, bounds = [], []

    def variable(price=0.0):
        objective.append(price)
        return len(objective) - 1

    def at_most_min(terms):
        index = variable()
        for term in terms:
            rows.append([(index, 1)] + [(i, -1) for i in term])
            bounds.append(0)
        return index

    def branch(probability, subtree):
        if not 0 <= probability <= 1:
            raise ValueError("Edge change probabilities must lie in [0, 1]")
        price = variable(probability)
        if subtree is None:
            return price, price
        bad, out = subtree
        return at_most_min([[price], [bad]]), at_most_min([[price], [out]])

    merge = object()
    stack, solved = [tree], []
    while stack:
        node = stack.pop()
        if node is None:
            solved.append(None)
        elif node is merge:
            p, q = stack.pop()
            right, left = solved.pop(), solved.pop()
            bl, el = branch(p, left)
            br, er = branch(q, right)
            solved.append((at_most_min([[el], [er], [bl, br]]),
                           at_most_min([[el, br], [bl, er]])))
        else:
            (p, left), (q, right) = node
            stack.extend(((p, q), merge, right, left))

    bad, out = solved[0]
    rows.append([(0, -1), (out if exclusion else bad, -1)])
    bounds.append(-1)
    entries = [(i, j, v) for i, row in enumerate(rows) for j, v in row]
    i, j, values = zip(*entries)
    matrix = coo_matrix((values, (i, j)), shape=(len(rows), len(objective))).tocsr()
    result = linprog(objective, A_ub=matrix, b_ub=bounds, bounds=(0, None), method="highs")
    if not result.success:
        raise RuntimeError(result.message)
    return result.fun
