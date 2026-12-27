"""DLT on a normalized fixed species DAG. See README for input and loss conventions."""

from math import inf


def postorder(graph, root, costs, loss_rule):
    if min(costs) < 0 or loss_rule not in ("2004", "2018"):
        raise ValueError("expected nonnegative event costs and a supported loss convention")
    visited = set()
    order = []

    def visit(s):
        if s in visited:
            return
        visited.add(s)
        entry = graph[s]
        if not isinstance(entry, str):
            kind, left, right = entry
            if kind not in ("speciation", "donor"):
                raise ValueError("unsupported branching type")
            visit(left)
            visit(right)
        order.append(s)

    visit(root)
    return order



def conditional(graph, order, costs, loss_rule, *, label=None, children=None):
    """Compute the exact/below tables for one leaf or one binary join."""
    dup, loss, transfer = costs
    is_leaf = children is None
    if not is_leaf:
        (left_exact, left_below), (right_exact, right_below) = children
    exact, below = {}, {}
    for s in order:
        entry = graph[s]
        if is_leaf:
            value = 0 if entry == label else inf
        else:
            value = dup + left_exact[s] + right_exact[s]
        if isinstance(entry, str):
            exact[s] = below[s] = value
            continue

        kind, v, w = entry
        donor = kind == "donor"
        if not is_leaf:
            split = min(left_below[v] + right_below[w], right_below[v] + left_below[w])
            value = min(value, split + (transfer if donor else 0))
            for child, horizontal in [(v, False), (w, donor)]:
                mixed_loss = (not donor) or (horizontal and loss_rule == "2018")
                toll = (loss if mixed_loss else 0) + (transfer if horizontal else 0)
                mixed = min(left_exact[s] + right_below[child], right_exact[s] + left_below[child])
                value = min(value, dup + mixed + toll)
        exact[s] = value
        below[s] = min(value, below[v] + (0 if donor else loss),
                       below[w] + loss + (transfer if donor else 0))
    return exact, below



def score(gene, graph, root, costs=(1, 1, 1), *, loss_rule="2018"):
    """Return the minimum score on a normalized valid host and a nested binary gene tree."""
    order = postorder(graph, root, costs, loss_rule)

    def subtree(g):
        if isinstance(g, str):
            return conditional(graph, order, costs, loss_rule, label=g)
        a, b = g
        return conditional(graph, order, costs, loss_rule, children=(subtree(a), subtree(b)))

    return min(subtree(gene)[0].values())
