"""Independent switching and bounded enumeration checks for the cherry-deficit solver."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
import random
from codisplay import cherry_network, codisplay, path_slots, tree_info


def canonical(a, b):
    return tuple(sorted((a,b), key=repr))


def displays(paths):
    """Expand path slots, choose incoming edges and suppress all unary vertices."""
    options = {v: [] for v in paths}
    for u, row in paths.items():
        for i,v in enumerate(row):
            options[v].append((u,i))
    roots = [v for v, ps in options.items() if not ps]
    assert len(roots) == 1
    root = roots[0]
    taxa = sorted(set(paths)-{root})
    assert all(len(options[x]) == 2 for x in taxa)
    trees = set()
    for choices in product(*(options[x] for x in taxa)):
        selected = set(choices)
        visited = set()
        def build(u):
            assert u not in visited
            visited.add(u)
            tree = u
            for i in reversed(range(len(paths[u]))):
                if (u,i) in selected:
                    tree = canonical(tree, build(paths[u][i]))
            return tree
        tree = build(root)
        assert visited == set(paths)
        trees.add(tree)
    return trees


def all_networks(n):
    """Enumerate independent explicit diagrams by component order, parents and path orders."""
    for order in permutations(range(n)):
        options = [list(combinations_with_replacement(order[:i],2)) for i in range(1,n)]
        for parents in product(*options):
            paths = {v: [] for v in order}
            for child, pair in zip(order[1:],parents):
                for parent in pair:
                    paths[parent].append(child)
            row_orders = [set(permutations(paths[u])) for u in order]
            for rows in product(*row_orders):
                yield dict(zip(order,rows))


def families(n):
    """Each bitmask is a set of simultaneously displayed FULL n-taxon trees."""
    ids, maximal, count = {}, set(), 0
    for paths in all_networks(n):
        count += 1
        group = displays(paths)
        for tree in group:
            ids.setdefault(tree,len(ids))
        mask = sum(1 << ids[tree] for tree in group)
        maximal.add(mask)
    masks = [s for s in maximal if not any(s != t and s & ~t == 0 for t in maximal)]
    return {i:t for t,i in ids.items()}, masks,count


def subseq(s,t):
    it = iter(t)
    return all(v in it for v in s)


def test_slots():
    rng = random.Random(27)
    cases = 0
    for n in range(1,5):
        for _ in range(100):
            quotas = {i:rng.randrange(1,3) for i in range(n)}
            words = [rng.sample(range(n),rng.randint(0,n)) for _ in range(rng.randrange(1,9))]
            slots = [v for v,k in quotas.items() for _ in range(k)]
            good = next((p for p in set(permutations(slots)) if all(subseq(s,p) for s in words)),None)
            result = path_slots(words,quotas)
            assert (result is not None) == (good is not None)
            if result is not None:
                assert Counter(result) == quotas and all(subseq(s,result) for s in words)
            cases += 1
    print('rows tested against all multiset permutations:',cases)


def test_cherry():
    cases = 0
    for n in range(2,7):
        pairs = list(combinations(range(n),2))
        for mask in range(1 << len(pairs)):
            selected = {edge for i,edge in enumerate(pairs) if mask & (1 << i)}
            paths = cherry_network(range(n),selected)
            # Independent brute-force criterion on every nonempty subset.
            feasible = all(any(sum(v in e and set(e) <= set(S) for e in selected) <= 2 for v in S)
                           for k in range(1,n+1) for S in combinations(range(n),k))
            assert (paths is not None) == feasible
            if feasible:
                covered = set().union(*(tree_info(t)[1] for t in displays(paths)))
                assert selected <= covered
            cases += 1
    print('all labelled simple cherry graphs on 2..6 taxa:',cases)


def test_trees():
    for n in (3,4):
        trees, masks, count = families(n)
        tested = positive = 0
        groups = (group for size in range(3,len(trees)+1) for group in combinations(trees,size))
        for group in groups:
            target = sum(1<<i for i in group)
            good = any(target & ~m == 0 for m in masks)
            profile = [trees[i] for i in group]
            paths = codisplay(profile)
            assert (paths is not None) == good, profile
            if good:
                assert set(profile) <= displays(paths)
            tested += 1
            positive += good
        print(f'{n} taxa: {count} independent diagrams, {len(trees)} full trees, {tested} profiles, {positive} feasible')


if __name__ == '__main__':
    test_slots()
    test_trees()
    test_cherry()
