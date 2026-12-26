"""Support block constructions for LCA comparisons with integer vertex names."""
from finite_cost import Problem
from ordinal_layers import Dag


def budget(m, s):
    """Upper bound for block size s when the compact model has at most m vertices."""
    if type(s) is not int or s <= 0 or type(m) is not int or m <= 0:
        raise ValueError('positive size parameters required')
    return 2*m + (m//s + 1) * ((s + 2*2**s)**2 + 2*m)


def compress(dag, s):
    """Route a rooted DAG without vertices of outdegree one via local blocks.

    Use Problem.compact before calling this function to apply the support bound.
    All original vertices retain their names and their reachability relation.
    """
    if type(s) is not int or s <= 0:
        raise ValueError('positive block width required')
    if any(len(cs) == 1 for cs in dag.graph.values()):
        raise ValueError('an old internal vertex needs two distinct children')
    output = {v: set(cs[:2]) for v, cs in dag.graph.items()}
    fresh = min(output) - 1
    for start in range(0, len(dag.order), s):
        block = dag.order[start:start+s]
        owners = {v: frozenset([v]) for v in block}
        twins = {}
        for x in dag.order:
            pred = frozenset(v for v in block if x != v and x in dag.down[v])
            if not pred:
                continue
            least = next((v for v in pred if all(v in dag.down[u] for u in pred)), None)
            if least is not None:
                output[least].add(x)
            else:
                if pred not in twins:
                    twins[pred] = fresh, fresh-1
                    for u in twins[pred]:
                        owners[u] = pred
                        output[u] = set()
                    fresh -= 2
                for u in twins[pred]:
                    output[u].add(x)
        for u, subset in owners.items():
            for v, target in owners.items():
                if v in dag.graph:
                    if all(v != p and v in dag.down[p] for p in subset):
                        output[u].add(v)
                elif subset < target:
                    output[u].add(v)
    return Dag({u: sorted(cs) for u, cs in output.items()})


def matrix_profile(matrix, mode):
    """Use a Boolean square to prescribe required or forbidden cross comparisons."""
    r = len(matrix)
    if not r or any(len(row) != r or any(type(v) is not bool for v in row) for row in matrix):
        raise ValueError('nonempty Boolean square required')
    required, forbidden = [], []
    graph = {a: [] for a in range(2*r+1)}
    graph[-2*r-1] = [0] + list(range(-2*r, 0))
    for i in range(1, 2*r+1):
        graph[-i] = [0, i]
    for i, row in enumerate(matrix, 1):
        for j, bit in enumerate(row, r+1):
            (required if bit else forbidden).append(((0, j), (0, i)))
            if bit:
                graph[-i].append(-j)
    return Problem(range(2*r+1), required, forbidden, mode), Dag(graph)
