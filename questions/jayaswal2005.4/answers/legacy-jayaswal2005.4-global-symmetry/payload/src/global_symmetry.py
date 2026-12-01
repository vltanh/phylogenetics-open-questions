#!/usr/bin/env python3
"""Exact global internal-state permutation optimization on a supplied tree.

All arithmetic is Fraction. Directed edge-cost tables may be arbitrary; the CLI
constructs squared antisymmetry tables from positive rational joint matrices.
Only a selected root's witness is expanded, avoiding quadratic output size.
"""
from __future__ import annotations
from fractions import Fraction
from itertools import permutations
import argparse
import json


def all_root_minima(vertices, edges, domains, costs):
    """Return every root's exact optimum, messages, and compact backpointers.

    costs[(u,v)][i][j] is the cost with edge directed u -> v, where i/j
    index domains[u]/domains[v]. Domains must be finite and nonempty.
    Arithmetic after cost construction: O(sum_{uv}|D_u||D_v|).
    """
    vertices = list(vertices)
    if not vertices or len(set(vertices)) != len(vertices):
        raise ValueError("Vertices must be nonempty and distinct")
    adjacent = {v: [] for v in vertices}
    for u, v in edges:
        if u == v or u not in adjacent or v not in adjacent or v in adjacent[u]:
            raise ValueError("Invalid or repeated edge")
        adjacent[u].append(v)
        adjacent[v].append(u)
    if len(edges) != len(vertices)-1:
        raise ValueError("Input must be a tree")
    start = vertices[0]
    parent = {start: None}
    order = [start]
    for u in order:
        for v in adjacent[u]:
            if v == parent[u]:
                continue
            if v in parent:
                raise ValueError("Input has a cycle")
            parent[v] = u
            order.append(v)
    if len(order) != len(vertices):
        raise ValueError("Input is disconnected")
    for u in vertices:
        if not domains[u]:
            raise ValueError("Every node domain must be nonempty")
        for v in adjacent[u]:
            table = costs[(u, v)]
            if len(table) != len(domains[u]) or any(len(row) != len(domains[v]) for row in table):
                raise ValueError("Cost table dimensions do not match domains")
    messages, choices = {}, {}
    evaluations = 0

    def send(u, v, inside):
        nonlocal evaluations
        value, arg = [], []
        for b in range(len(domains[v])):
            candidates = [costs[(v,u)][b][a] + inside[a]
                          for a in range(len(domains[u]))]
            evaluations += len(candidates)
            a = min(range(len(candidates)), key=candidates.__getitem__)
            value.append(candidates[a])
            arg.append(a)
        messages[(u,v)], choices[(u,v)] = value, arg

    for u in reversed(order[1:]):
        inside = [sum((messages[(w,u)][a] for w in adjacent[u] if w != parent[u]), Fraction())
                  for a in range(len(domains[u]))]
        send(u, parent[u], inside)
    root_scores, root_choices = {}, {}
    for u in order:
        total = [sum((messages[(w,u)][a] for w in adjacent[u]), Fraction())
                 for a in range(len(domains[u]))]
        a = min(range(len(total)), key=total.__getitem__)
        root_choices[u], root_scores[u] = a, total[a]
        for v in adjacent[u]:
            if parent.get(v) == u:
                send(u, v, [total[a]-messages[(v,u)][a] for a in range(len(domains[u]))])
    return {"scores": root_scores, "root_choices": root_choices,
            "messages": messages, "choices": choices,
            "adjacent": adjacent, "evaluations": evaluations}


def witness(solution, root):
    labels = {root: solution["root_choices"][root]}
    stack = [(root, None)]
    while stack:
        u, parent = stack.pop()
        for v in solution["adjacent"][u]:
            if v != parent:
                labels[v] = solution["choices"][(v,u)][labels[u]]
                stack.append((v,u))
    return labels


def energy(vertices, edges, costs, labels, root):
    adj = {v: [] for v in vertices}
    for u,v in edges:
        adj[u].append(v); adj[v].append(u)
    value = Fraction()
    stack = [(root, None)]
    while stack:
        u, parent = stack.pop()
        for v in adj[u]:
            if v != parent:
                value += costs[(u,v)][labels[u]][labels[v]]
                stack.append((v,u))
    return value


def verify_certificate(vertices, edges, domains, costs, solution):
    adj, messages = solution["adjacent"], solution["messages"]
    for u,v in list(messages):
        for b in range(len(domains[v])):
            candidates = [costs[(v,u)][b][a] + sum(
                (messages[(w,u)][a] for w in adj[u] if w != v), Fraction())
                for a in range(len(domains[u]))]
            a = solution["choices"][(u,v)][b]
            assert messages[(u,v)][b] == candidates[a] == min(candidates)
    for root in vertices:
        x = witness(solution, root)
        assert energy(vertices, edges, costs, x, root) == solution["scores"][root]
    return True


def asymmetry(matrix, sigma, tau):
    """Full squared Frobenius antisymmetry (twice the upper-triangle sum)."""
    k = len(matrix)
    return sum(((matrix[sigma[i]][tau[j]]-matrix[sigma[j]][tau[i]])**2
                for i in range(k) for j in range(k)), Fraction())


def matrix_problem(data):
    vertices, leafset = list(data["vertices"]), set(data["leaves"])
    if not leafset.issubset(vertices):
        raise ValueError("Unknown leaf")
    k = int(data["alphabet_size"])
    if k < 2:
        raise ValueError("Alphabet must have at least two states")
    identity, permutations_all = tuple(range(k)), list(permutations(range(k)))
    domains = {v: [identity] if v in leafset else permutations_all for v in vertices}
    edges, costs, margins = [], {}, {}
    for edge in data["edges"]:
        u,v = edge["ends"]
        q = [[Fraction(x) for x in row] for row in edge["joint"]]
        if len(q) != k or any(len(row) != k for row in q):
            raise ValueError("Wrong matrix dimensions")
        if any(x <= 0 for row in q for x in row) or sum(map(sum,q)) != 1:
            raise ValueError("Joint matrices must be strictly positive and normalized")
        for node, marginal in [(u,tuple(map(sum,q))),
                               (v,tuple(sum(q[i][j] for i in range(k)) for j in range(k)))]:
            if node in margins and margins[node] != marginal:
                raise ValueError("Incident edge marginals disagree")
            margins[node] = marginal
        table = [[asymmetry(q,s,t) for t in domains[v]] for s in domains[u]]
        costs[(u,v)] = table
        costs[(v,u)] = list(map(list,zip(*table)))
        edges.append((u,v))
    return vertices, edges, domains, costs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON file with positive rational joint edge matrices")
    parser.add_argument("--root", help="Root at which to expand a witness")
    args = parser.parse_args()
    with open(args.input) as f:
        data = json.load(f)
    vertices, edges, domains, costs = matrix_problem(data)
    solution = all_root_minima(vertices, edges, domains, costs)
    verify_certificate(vertices,edges,domains,costs,solution)
    root = args.root or vertices[0]
    if root not in domains:
        raise ValueError("Unknown root")
    labels = witness(solution,root)
    print(json.dumps({"status":"exact rational optimization; no statistical p-value",
        "scores":{v:str(x) for v,x in solution["scores"].items()},
        "root":root, "permutations":{v:domains[v][labels[v]] for v in vertices},
        "simultaneously_symmetric":solution["scores"][root] == 0,
        "table_evaluations":solution["evaluations"]},indent=2))

if __name__ == "__main__":
    main()
