#!/usr/bin/env python3
"""Independent literal-graph replay of the attachment and iteration claims."""
from collections import Counter
from itertools import permutations
import json
from pathlib import Path
import random
from merger import (Tree, add_edge, subdivide, join, edge_distances, ancestor_distance,
                    predicted_splits, root_sides, restriction, caterpillar, pendant,
                    attachment_edge, parse_newick, analyze)


def labeled_binary_trees(n):
    base = Tree({0:{3}, 1:{3}, 2:{3}, 3:{0,1,2}}, {i:f'A{i}' for i in range(3)})
    trees = [base]
    for size in range(3,n):
        new = {}
        for t in trees:
            for e in t.edges():
                u = t.copy(); w = subdivide(u,e); v = max(u.adj)+1
                add_edge(u,w,v); u.labels[v] = f'A{size}'
                new[u.splits()] = u
        trees = list(new.values())
    return trees


def check_pair(left, right, counts):
    E,F = left.canonical_edges(),right.canonical_edges()
    dA = {e:edge_distances(left,e) for e in left.edges()}
    dB = {f:edge_distances(right,f) for f in right.edges()}
    states = []
    for c,e in E.items():
        for d,f in F.items():
            g = join(left,right,e,f)
            assert g.splits() == predicted_splits(left,right,c,d)
            assert restriction(g,left.taxa()).splits() == left.splits()
            assert restriction(g,right.taxa()).splits() == right.splits()
            assert attachment_edge(g,left) == e and attachment_edge(g,right) == f
            assert parse_newick(g.newick()).splits() == g.splits()
            states.append((c,d,e,f,g.splits()))
    assert len({s[-1] for s in states}) == len(E)*len(F)
    for c,d,e,f,S in states:
        for cc,dd,ee,ff,R in states:
            expected = dA[e][ee]+dB[f][ff]
            assert len(S-R) == expected
            assert ancestor_distance(E,c,cc)+ancestor_distance(F,d,dd) == expected
            counts['ordered_merger_comparisons'] += 1
    counts['literal_mergers'] += len(states)
    counts['constraint_pairs'] += 1


def balanced_halves(tree):
    leaves = tree.taxa()
    sides = [tree.side(e) for e in tree.edges()]
    best = max(min(len(s), len(leaves-s)) for s in sides)
    cut, = [s for s in sides if min(len(s), len(leaves-s)) == best]
    assert len(cut) * 2 == len(leaves)
    return cut, leaves-cut


def check_blocks(k, counts):
    constraints = {b: caterpillar(k, b) for b in "ABCD"}
    blocks = frozenset(t.taxa() for t in constraints.values())
    candidates = {}
    for order in permutations("ABCD"):
        key = "".join(order)
        tree = constraints[key[0]]
        for left, right in zip(key, key[1:]):
            subtree = constraints[right]
            tree = join(tree, subtree, pendant(tree, f"{left}{k-1}"), pendant(subtree, right+"0"))
        tree.validate(binary=True)
        # Obtain the partition by cutting the adjacency graph, without position information.
        partition = frozenset(s for half in balanced_halves(tree)
                              for s in balanced_halves(restriction(tree, half)))
        assert partition == blocks
        for t in constraints.values():
            assert restriction(tree, t.taxa()).splits() == t.splits()
        splits = tree.splits(nontrivial=True)
        assert len(splits) == 4*k-3
        assert all(sum(bool(b & s) and bool(b - s) for b in blocks) <= 1 for s in splits)
        labels = [f"{b}{i}" for b in key for i in range(k)]
        prefixes = [frozenset(labels[:i]) for i in range(2, 4*k-1)]
        oriented = {tree.taxa() - s if "A0" in s else s for s in prefixes}
        assert splits == oriented
        candidates[key] = splits
        counts['four_block_mergers'] += 1
    truth, guide = candidates["ABCD"], candidates["BDAC"]
    assert truth.isdisjoint(guide)
    assert len(truth ^ guide) == 2*(4*k-3)
    best = {s for s in candidates.values() if not guide-s}
    assert best == {guide}
    counts['complete_degradation'] += 1


def main():
    import argparse
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = argparse.ArgumentParser()
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    counts = Counter()
    right = caterpillar(3,'B')
    expected = {3:1,4:3,5:15,6:105}
    for n in range(3,7):
        ts = labeled_binary_trees(n)
        assert len(ts) == expected[n]
        for t in ts:
            t.validate(binary=True); check_pair(t,right,counts)
        counts['local_binary_trees'] += len(ts)
    # Multifurcations test the unrestricted finite split-coordinate identity.
    for n in range(4,9):
        star = Tree({i:{n} for i in range(n)} | {n:set(range(n))},
                    {i:f'A{i}' for i in range(n)})
        check_pair(star,right,counts)
    rng = random.Random(20261129)
    for _ in range(30):
        a,b = rng.randrange(3,10),rng.randrange(3,10)
        A,B = caterpillar(a,'A'),caterpillar(b,'B')
        E,F = A.canonical_edges(),B.canonical_edges()
        for _ in range(20):
            c,cc = rng.choices(list(E),k=2); d,dd = rng.choices(list(F),k=2)
            T,G = join(A,B,E[c],F[d]),join(A,B,E[cc],F[dd])
            got = analyze(T,G,A.taxa())
            assert got['FN'] == ancestor_distance(E,c,cc)+ancestor_distance(F,d,dd)
            counts['larger_pair_samples'] += 1
    # Sharpness for every sampled pair of arbitrary block sizes.
    for a in range(3,21):
        for b in range(3,21):
            A,B = caterpillar(a,'A'),caterpillar(b,'B')
            T = join(A,B,pendant(A,'A0'),pendant(B,'B0'))
            G = join(A,B,pendant(A,f'A{a-1}'),pendant(B,f'B{b-1}'))
            assert len(T.splits()-G.splits()) == a+b-4
            assert len(T.splits(nontrivial=True)&G.splits(nontrivial=True)) == 1
            counts['sharp_block_size_pairs'] += 1
    # All candidate outputs and all optimizer ties for the iterative witness.
    for k in range(3,9):
        A,B = caterpillar(k,'A'),caterpillar(k,'B')
        T = join(A,B,pendant(A,'A0'),pendant(B,'B0'))
        G = join(A,B,pendant(A,f'A{k-1}'),pendant(B,f'B{k-1}'))
        C = [join(A,B,e,f) for e in A.edges() for f in B.edges()]
        current = T
        for iteration in range(6):
            best_balance = max(min(len(current.side(e)),2*k-len(current.side(e))) for e in current.edges())
            cuts = [current.side(e) for e in current.edges()
                    if min(len(current.side(e)),2*k-len(current.side(e))) == best_balance]
            assert len(cuts) == 1 and cuts[0] in (A.taxa(),B.taxa())
            assert restriction(current,A.taxa()).splits() == A.splits()
            assert restriction(current,B.taxa()).splits() == B.splits()
            scores = [len(G.splits()-candidate.splits()) for candidate in C]
            opts = [candidate for candidate,score in zip(C,scores) if score == min(scores)]
            assert len(opts) == 1 and opts[0].splits() == G.splits()
            current = opts[0]
            assert len(T.splits()-current.splits()) == 2*k-4
            counts['centroid_iterations'] += 1
    for k in (*range(3, 13), 16, 32):
        check_blocks(k, counts)
    # Empirical distribution of uniform attachment distances.
    for n in range(3,101):
        A = caterpillar(n,'A'); distances = edge_distances(A,pendant(A,'A0'))
        hist = Counter(distances.values())
        assert hist == Counter({0:1} | {d:2 for d in range(1,n-1)})
        assert sum(distances.values()) == (n-2)*(n-1)
        counts['uniform_guide_distribution_checks'] += 1
    result = {'status': 'passed', 'counts': dict(counts)}
    out = Path(__file__).with_name('verification.json')
    if args.record:
        out.write_text(json.dumps(result, indent=2) + '\n')
    else:
        assert json.loads(out.read_text()) == result
    print('Graph checks passed.')


if __name__ == '__main__': main()
