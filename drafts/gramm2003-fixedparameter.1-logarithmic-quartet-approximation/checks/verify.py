"""Finite checks with independent full-tree and ordered-partition enumeration."""
from functools import cache
from itertools import combinations, product
from random import Random
from argparse import ArgumentParser

from spine import fit_order, solve_rooted, solve_quartets


@cache
def all_trees(taxa):
    if len(taxa) == 1:
        return (taxa[0],)
    trees = []
    # Put the first taxon on the left to quotient the two child orders.
    for size in range(len(taxa)-1):
        for subset in combinations(taxa[1:], size):
            left = (taxa[0],) + subset
            right = tuple(x for x in taxa if x not in left)
            trees.extend((a,b) for a in all_trees(left) for b in all_trees(right))
    return tuple(trees)


def leaf_clusters(tree):
    clusters = set()
    def visit(node):
        if isinstance(node, int):
            return frozenset((node,))
        leaves = visit(node[0]) | visit(node[1])
        clusters.add(leaves)
        return leaves
    visit(tree)
    return clusters


def project(taxa, tree, arity):
    clusters = leaf_clusters(tree)
    signature = []
    for group in combinations(taxa, arity):
        members = set(group)
        for clade in clusters:
            inside = members & clade
            if len(inside) == 2:
                if arity == 3:
                    signature.append(next(iter(members-inside)))
                else:
                    side = inside if group[0] in inside else members-inside
                    signature.append(next(iter(side-{group[0]})))
                break
        else:
            raise AssertionError("missing binary restriction")
    return tuple(signature)


def dist(x, y):
    return sum(a != b for a,b in zip(x,y))


def check_orders():
    taxa = tuple(range(4))
    pairs = tuple(combinations(taxa,2))
    valid = {tuple((r[a]>r[b])-(r[a]<r[b]) for a,b in pairs)
             for r in product(range(4),repeat=4)}
    assert len(valid) == 75
    for raw in product((-1,0,1),repeat=6):
        blocks = fit_order(taxa,dict(zip(pairs,raw)))
        ranks = {a:i for i,block in enumerate(blocks) for a in block}
        assert set(ranks) == set(taxa)
        fitted = tuple((ranks[a]>ranks[b])-(ranks[a]<ranks[b]) for a,b in pairs)
        assert fitted in valid
        opt = min(dist(raw,v) for v in valid)
        assert dist(raw,fitted) <= 9*opt
    return 3**6


def check_tables(taxa, arity, samples, rng):
    groups = tuple(combinations(taxa,arity))
    if arity == 3:
        trees = all_trees(taxa)
    else:
        trees = ((taxa[0],x) for x in all_trees(taxa[1:]))
    realizable = {project(taxa,tree,arity) for tree in trees}
    choices = [g if arity==3 else g[1:] for g in groups]
    if samples is None:
        inputs = product(*choices)
    else:
        extra = {tuple(rng.choice(group) for group in choices) for _ in range(samples)}
        # Check every consistent table, and a single edit to every such table.
        for sol in sorted(realizable):
            i = rng.randrange(len(groups))
            new = rng.choice([v for v in choices[i] if v != sol[i]])
            extra.add(sol[:i]+(new,)+sol[i+1:])
        inputs = sorted(realizable | extra)
    count = exact = worst_num = 0
    worst_den = 1
    for raw in inputs:
        observed = dict(zip(groups,raw))
        if arity == 3:
            tree = solve_rooted(taxa,observed)
            score = dist(raw,project(taxa,tree,arity))
        else:
            score, tree = solve_quartets(taxa,observed)
            assert score == dist(raw,project(taxa,tree,arity))
        opt = min(dist(raw,valid) for valid in realizable)
        assert score >= opt
        if not opt:
            assert score == 0
        if opt and score*worst_den > opt*worst_num:
            worst_num, worst_den = score, opt
        count += 1
        exact += score == opt
    return count,exact,(worst_num,worst_den)


def check_large_spine():
    taxa = tuple(range(16))
    tree = taxa[-1]
    for leaf in reversed(taxa[:-1]):
        tree = (leaf, tree)
    for arity in (3, 4):
        groups = list(combinations(taxa, arity))
        truth = project(taxa, tree, arity)
        observed = dict(zip(groups, truth))
        # In the rooted ladder, pivot 0 sees a 15-leaf block, over the 7/8 cap.
        # Other pivots must recover the same clean tree. The quartet check also
        # exercises the independent rooted-to-unrooted transfer on every anchor.
        for replacements in (0, 1):
            if replacements:
                group = groups[0]
                choices = group if arity == 3 else group[1:]
                observed[group] = next(x for x in choices if x != observed[group])
                # Check an inconsistent restriction with one more taxon, proving
                # that the planted one-error tree is optimal for the full table.
                scope = tuple(range(arity+1))
                inside = tuple(observed[g] for g in combinations(scope,arity))
                assert all(inside != project(scope,t,arity) for t in all_trees(scope))
            if arity == 3:
                fitted = solve_rooted(taxa,observed)
            else:
                _, fitted = solve_quartets(taxa,observed)
            assert dist(project(taxa,fitted,arity),tuple(observed.values())) == replacements


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--all-five-rooted", action="store_true",
                        help="also compare all 59,049 rooted tables on five taxa to exact optima")
    args = parser.parse_args()
    print("Four-taxon comparison tables checked:",check_orders())
    rng = Random(20261201)
    for n,arity,samples in ((4,3,None),(5,4,None),(5,3,200),(6,4,150),(6,3,80)):
        res = check_tables(tuple(range(n)),arity,samples,rng)
        print(f"n={n}, arity={arity}: {res[0]} tables, {res[1]} optimal, "
              f"largest observed cost/optimum {res[2][0]}/{res[2][1]}")
    check_large_spine()
    print("16-taxon planted rooted and unrooted zero- and one-error checks passed.")
    if args.all_five_rooted:
        result = check_tables(tuple(range(5)),3,None,rng)
        print("Exhaustive five-taxon rooted tables (tested, optimal, worst ratio):",result)
