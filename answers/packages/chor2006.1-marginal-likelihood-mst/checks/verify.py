"""Exact pruning and pair-product checks for binary and three-state examples."""

from fractions import Fraction as F
from itertools import product
from math import prod

from solver import Tree, entropy_spanning_tree, fit


def adjacency(tree):
    graph = [{} for _ in range(tree.vertex_count)]
    for a, b, p in tree.edges:
        graph[a][b] = graph[b][a] = p
    return graph


def transition(p, states, a, b):
    return 1-p if a == b else p/(states-1)


def pruning(tree, states, pattern):
    observed = dict(zip(tree.leaf_vertices, pattern))
    graph = adjacency(tree)

    def visit(vertex, parent):
        child_vectors = [(edge, visit(c, vertex)) for c, edge in graph[vertex].items() if c != parent]
        return [int(vertex not in observed or observed[vertex] == s) *
                prod(sum(transition(edge, states, s, t)*v[t] for t in range(states))
                     for edge, v in child_vectors) for s in range(states)]

    return sum(visit(0, None))


def cyclic_paths(tree):
    graph = adjacency(tree)
    observed = {v: i for i, v in enumerate(tree.leaf_vertices)}
    root = tree.leaf_vertices[0]
    paths = {}
    order = []

    def dfs(v, parent, path):
        if v in observed:
            order.append(observed[v])
            paths[observed[v]] = path
        for w in sorted(graph[v]):
            if w != parent:
                dfs(w, v, path | {tuple(sorted((v,w)))})

    dfs(root, None, set())
    cyclic = [(i, j, paths[i] ^ paths[j]) for i,j in zip(order, order[1:]+order[:1])]
    assert all(sum((a,b) in path for _,_,path in cyclic) == 2 for a,b,_ in tree.edges)
    return cyclic


def check_comparator(tree, states):
    cyclic = cyclic_paths(tree)
    x = F(states-1, states)
    probs = {(a,b): p for a,b,p in tree.edges}
    fitted = [(i,j,x*(1-prod(1-probs[e]/x for e in path))) for i,j,path in cyclic]
    site_cache = {}
    for pattern in product(range(states), repeat=len(tree.leaf_vertices)):
        likelihood = pruning(tree, states, pattern)
        assert likelihood**2 <= prod(transition(p,states,pattern[i],pattern[j]) for i,j,p in fitted)
        site_cache[pattern] = likelihood
    return site_cache


def compare_alignment(rows, states, counts, comp_law):
    fitted = fit(rows, states, counts)
    spanning = entropy_spanning_tree(rows, states, counts)
    graph = adjacency(fitted)
    assert len(fitted.edges) == fitted.vertex_count-1
    assert all(len(neighbors) == (1 if v in fitted.leaf_vertices else 3)
               for v,neighbors in enumerate(graph))
    score, comparator = F(1), F(1)
    for pattern, c in zip(zip(*rows), counts):
        marginal = pruning(fitted, states, pattern)
        assert marginal == prod(transition(p,states,pattern[i],pattern[j]) for i,j,p in spanning)
        score *= marginal**c
        comparator *= comp_law[pattern]**c
    m = len(rows)
    assert score**m >= comparator**(2*(m-1))


def main():
    checks = 0
    for states in (2, 3):
        alphabet = range(states)
        patterns = tuple(product(alphabet, repeat=4))
        limit = F(states-1,states)
        for side in (1,2,3):
            rest = [j for j in range(1,4) if j != side]
            for values in product((F(0), F(1,5), limit), repeat=3):
                ps = values + (F(1,7), values[0])
                endpoints = ((0,4),(side,4),(rest[0],5),(rest[1],5),(4,5))
                cmp = Tree((0,1,2,3), 6, tuple((a,b,p) for (a,b),p in zip(endpoints,ps)))
                cmp_law = check_comparator(cmp, states)
                for a,b in zip(patterns, reversed(patterns)):
                    rows = tuple(zip(a,b,patterns[0]))
                    compare_alignment(rows, states, (1,3,5), cmp_law)
                    checks += 1
    for m in (3,4,7):
        count = 40
        rows = [[int(i == j) for j in range(m)] + [0]*(count-m) for i in range(m)]
        complete = fit(rows)
        p = F(2,count)
        likelihood = prod(pruning(complete, 2, pattern) for pattern in zip(*rows))
        assert likelihood == (p**2*(1-p)**(count-2))**(m-1)
    print(f"{checks} exact alignment/comparator tests and their per-pattern product bounds passed")
    print("Sharpness family reproduces the predicted fitted likelihood")


if __name__ == "__main__":
    main()
