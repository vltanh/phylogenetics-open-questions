#!/usr/bin/env python3
"""Exact rooted triplet comparison in O(n + q1*q2) arithmetic operations.

Input trees are rooted Newick with the same unique leaf labels. Branch lengths
and internal labels are ignored. Optional nonnegative integer taxon weights
assign product weight w[a]*w[b]*w[c] to a three-label set.
"""
from __future__ import annotations

import argparse
import json
import re
from dataclasses import dataclass
from pathlib import Path


@dataclass
class Tree:
    parent: list[int]
    leaves: dict[str, int]

    def children(self):
        q = len(self.parent)
        if not q or self.parent[0] != -1:
            raise ValueError("A tree needs an internal root (at least two leaves)")
        ch = [[] for _ in range(q)]
        degree = [0] * q
        for u in range(1, q):
            p = self.parent[u]
            if not 0 <= p < u:
                raise ValueError("Internal nodes must be numbered in preorder")
            ch[p].append(u)
            degree[p] += 1
        for p in self.leaves.values():
            if not 0 <= p < q:
                raise ValueError("Invalid leaf parent")
            degree[p] += 1
        if any(d < 2 for d in degree):
            raise ValueError("Every internal node must have at least two children")
        return ch


def parse_newick(text: str) -> Tree:
    """Iterative parser: quoted labels supported; no unary internal vertices."""
    token_re = re.compile(r"\s*(\[[^\]]*\]|'(?:[^']|'')*'|[(),:;]|[^\s(),:;\[\]]+)")
    tokens = [m.group(1) for m in token_re.finditer(text)]
    tokens = [t for t in tokens if not t.startswith('[')]
    parents, leaves, stack = [], {}, []
    expect_subtree, closed, ended = True, False, False
    i = 0
    while i < len(tokens):
        t = tokens[i]
        if ended:
            raise ValueError("Trailing content after semicolon")
        if t == '(':
            if not expect_subtree:
                raise ValueError("Missing comma")
            if not stack and parents:
                raise ValueError("Multiple roots")
            parents.append(stack[-1] if stack else -1)
            stack.append(len(parents) - 1)
            expect_subtree, closed = True, False
        elif t == ',':
            if expect_subtree or not stack:
                raise ValueError("Unexpected comma")
            expect_subtree, closed = True, False
        elif t == ')':
            if expect_subtree or not stack:
                raise ValueError("Unexpected close parenthesis")
            stack.pop()
            expect_subtree, closed = False, True
        elif t == ':':
            if expect_subtree or i + 1 >= len(tokens):
                raise ValueError("Missing branch length")
            i += 1
            float(tokens[i])
            closed = False
        elif t == ';':
            if stack or expect_subtree:
                raise ValueError("Unfinished tree")
            ended = True
        elif expect_subtree:
            if not stack:
                raise ValueError("At least two leaves are required")
            label = t[1:-1].replace("''", "'") if t.startswith("'") else t
            if label in leaves:
                raise ValueError("Duplicate leaf label: " + label)
            leaves[label] = stack[-1]
            expect_subtree, closed = False, False
        elif closed:
            closed = False  # internal label
        else:
            raise ValueError("Unexpected token: " + t)
        i += 1
    if stack or expect_subtree:
        raise ValueError("Unfinished tree")
    tree = Tree(parents, leaves)
    tree.children()
    return tree


def _prefix_rows(a, parent):
    """Sum over descendants of the first (row) coordinate."""
    out = [r[:] for r in a]
    for u in range(len(parent) - 1, 0, -1):
        p = parent[u]
        for v, x in enumerate(out[u]):
            out[p][v] += x
    return out


def _prefix_cols(a, parent):
    out = [r[:] for r in a]
    for row in out:
        for v in range(len(parent) - 1, 0, -1):
            row[parent[v]] += row[v]
    return out


def _three_matching6(t, r2, r3, c2, c3, s2, s3, h, jr, jc):
    return t**3 - 3*t*(r2+c2) + 2*(r3+c3) + 3*t*s2 + 6*h - 6*(jr+jc) + 4*s3


def compare_rook(t1: Tree, t2: Tree, weights: dict[str, int] | None = None) -> dict:
    """Return all five topology-agreement classes and exact distance."""
    c1, c2 = t1.children(), t2.children()
    if t1.leaves.keys() != t2.leaves.keys():
        raise ValueError("The two leaf label sets must be identical")
    if weights is None:
        weights = dict.fromkeys(t1.leaves, 1)
    if weights.keys() != t1.leaves.keys():
        raise ValueError("Weights must specify every leaf exactly once")
    if any(type(w) is not int or w < 0 for w in weights.values()):
        raise ValueError("Weights must be nonnegative integers")
    q1, q2 = len(c1), len(c2)
    atom = [[[0] * q2 for _ in range(q1)] for _ in range(3)]
    for x, u in t1.leaves.items():
        v, w = t2.leaves[x], weights[x]
        for k in range(3):
            atom[k][u][v] += w**(k+1)
    left = [_prefix_cols(a, t2.parent) for a in atom]
    right = [_prefix_rows(a, t1.parent) for a in atom]
    inter = [_prefix_rows(a, t1.parent) for a in left]
    m, m2, m3 = inter
    mass = m[0][0]
    total6 = mass**3 - 3*mass*m2[0][0] + 2*m3[0][0]
    common_resolved6 = common_fan6 = 0
    cells = row_steps = col_steps = pair_steps = 0
    for u in range(q1):
        for v in range(q2):
            cells += 1
            t = m[u][v]
            pair2 = t*t - m2[u][v]
            r2, r3 = left[1][u][v], left[2][u][v]
            cc2, cc3 = right[1][u][v], right[2][u][v]
            s2, s3 = atom[1][u][v], atom[2][u][v]
            h, jr, jc = atom[2][u][v], left[2][u][v], right[2][u][v]
            for a in c1[u]:
                row_steps += 1
                r = m[a][v]
                pair2 -= r*r - m2[a][v]
                r2 += r*r
                r3 += r**3
                s2 += right[1][a][v]
                s3 += right[2][a][v]
                h += r * right[1][a][v]
                jr += r * right[1][a][v]
            for b in c2[v]:
                col_steps += 1
                c = m[u][b]
                pair2 -= c*c - m2[u][b]
                cc2 += c*c
                cc3 += c**3
                s2 += left[1][u][b]
                s3 += left[2][u][b]
                h += c * left[1][u][b]
                jc += c * left[1][u][b]
            for a in c1[u]:
                for b in c2[v]:
                    pair_steps += 1
                    x, r, c = m[a][b], m[a][v], m[u][b]
                    pair2 += x*x - m2[a][b]
                    s2 += x*x
                    s3 += x**3
                    h += x*r*c
                    jr += x*x*r
                    jc += x*x*c
            common_resolved6 += 3*pair2*(mass-m[u][0]-m[0][v]+t)
            common_fan6 += _three_matching6(t,r2,r3,cc2,cc3,s2,s3,h,jr,jc)
    assert all(x % 6 == 0 for x in (total6, common_resolved6, common_fan6))
    total, same, fans = total6//6, common_resolved6//6, common_fan6//6

    def resolved(children, sums1, sums2):
        two = 0
        for u, ch in enumerate(children):
            pair = sums1[u]**2 - sums2[u]
            pair -= sum(sums1[a]**2 - sums2[a] for a in ch)
            two += pair * (mass - sums1[u])
        assert two % 2 == 0
        return two//2

    r1 = resolved(c1, [r[0] for r in m], [r[0] for r in m2])
    r2 = resolved(c2, m[0], m2[0])
    both = r1+r2-total+fans
    conflict, only1, only2 = both-same, r1-both, r2-both
    assert min(same, fans, conflict, only1, only2) >= 0
    assert same+fans+conflict+only1+only2 == total
    assert cells+row_steps+col_steps+pair_steps == (2*q1-1)*(2*q2-1)
    return dict(n=len(t1.leaves), q1=q1, q2=q2, total_weight=total,
                distance=total-same-fans, same_resolved=same, both_fan=fans,
                conflicting_resolved=conflict, only_first_resolved=only1,
                only_second_resolved=only2,
                internal_loop_steps=cells+row_steps+col_steps+pair_steps)


def compare(t1: Tree, t2: Tree, weights: dict[str, int] | None = None) -> dict:
    """Sparse evaluation of the Bansal--Dong--Fernandez-Baca counting identities.

    All singleton-child terms are zero. Only the internal-parent contingency
    matrix, its double subtree sums, and internal child lists are traversed.
    The independent ``compare_rook`` method is retained for cross-checking.
    """
    c1, c2 = t1.children(), t2.children()
    if t1.leaves.keys() != t2.leaves.keys():
        raise ValueError("The two leaf label sets must be identical")
    if weights is None:
        weights = dict.fromkeys(t1.leaves, 1)
    if weights.keys() != t1.leaves.keys():
        raise ValueError("Weights must specify every leaf exactly once")
    if any(type(w) is not int or w < 0 for w in weights.values()):
        raise ValueError("Weights must be nonnegative integers")
    q1, q2 = len(c1), len(c2)
    atom = [[[0]*q2 for _ in range(q1)] for _ in range(2)]
    total3 = 0
    for x, u in t1.leaves.items():
        v, w = t2.leaves[x], weights[x]
        atom[0][u][v] += w
        atom[1][u][v] += w*w
        total3 += w**3
    m,m2 = [_prefix_rows(_prefix_cols(a,t2.parent),t1.parent) for a in atom]
    mass = m[0][0]
    total6 = mass**3-3*mass*m2[0][0]+2*total3
    shared2, shared_steps = 0, 0
    for u in range(q1):
        for v in range(q2):
            shared_steps += 1
            z = m[u][v]**2-m2[u][v]
            for a in c1[u]:
                shared_steps += 1
                z -= m[a][v]**2-m2[a][v]
            for b in c2[v]:
                shared_steps += 1
                z -= m[u][b]**2-m2[u][b]
            for a in c1[u]:
                for b in c2[v]:
                    shared_steps += 1
                    z += m[a][b]**2-m2[a][b]
            shared2 += z*(mass-m[u][0]-m[0][v]+m[u][v])

    def mixed2(a_children,b_children,overlap,squares):
        steps = 0
        def gamma2(u,a,v):
            nonlocal steps
            steps += 1
            x = overlap[a][v]
            y = overlap[0][v]-overlap[u][v]
            value = (x*x-squares[a][v])*y
            for b in b_children[v]:
                steps += 1
                xb = overlap[a][b]
                yb = overlap[0][b]-overlap[u][b]
                value -= y*(xb*xb-squares[a][b])+2*xb*yb*(x-xb)
            return value
        result = 0
        for u in range(len(a_children)):
            for v in range(len(b_children)):
                result += gamma2(u,u,v)
                for a in a_children[u]:
                    result -= gamma2(u,a,v)
        return result,steps

    only1_2, steps1 = mixed2(c1,c2,m,m2)
    transpose = lambda a: list(map(list,zip(*a)))
    only2_2, steps2 = mixed2(c2,c1,transpose(m),transpose(m2))
    resolved1_2 = 0
    for u,ch in enumerate(c1):
        pairs2 = m[u][0]**2-m2[u][0]
        pairs2 -= sum(m[a][0]**2-m2[a][0] for a in ch)
        resolved1_2 += pairs2*(mass-m[u][0])
    assert total6 % 6 == 0
    assert all(x % 2 == 0 for x in (shared2,only1_2,only2_2,resolved1_2))
    total,same,only1,only2 = total6//6,shared2//2,only1_2//2,only2_2//2
    conflict = resolved1_2//2-same-only1
    fans = total-same-conflict-only1-only2
    assert min(same,only1,only2,conflict,fans) >= 0
    expected = (2*q1-1)*(2*q2-1)
    assert shared_steps == steps1 == steps2 == expected
    return dict(n=len(t1.leaves),q1=q1,q2=q2,total_weight=total,
                distance=conflict+only1+only2,same_resolved=same,both_fan=fans,
                conflicting_resolved=conflict,only_first_resolved=only1,
                only_second_resolved=only2,
                internal_loop_steps=shared_steps+steps1+steps2)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('first', type=Path, help='First rooted Newick file')
    p.add_argument('second', type=Path, help='Second rooted Newick file')
    p.add_argument('--weights', type=Path, help='JSON map of labels to nonnegative integers')
    a = p.parse_args()
    w = json.loads(a.weights.read_text()) if a.weights else None
    print(json.dumps(compare(parse_newick(a.first.read_text()), parse_newick(a.second.read_text()), w), indent=2))


if __name__ == '__main__':
    main()
