"""Independent Fitch assignment, progressive alignment, quartet and rank checks."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from random import Random
from quartet import SPLITS, guard, quartet_summary, weighting


def fitch(col, topology):
    def visit(node):
        if isinstance(node, int):
            return {col[node]}, 0
        u, p = visit(node[0])
        v, q = visit(node[1])
        return (u & v, p + q) if u & v else (u | v, p + q + 1)
    return visit(topology)[1]


def all_costs(rows, w):
    return [sum(weight * fitch(col, t) for col, weight in zip(zip(*rows), w)) for t in SPLITS]


def merge_tree(rows, weights):
    members = [(i,) for i in range(len(rows))]
    trees = {g: g[0] for g in members}
    def distance(g, h):
        return Fraction(sum(sum(w*(a != b) for w, a, b in zip(weights, rows[i], rows[j]))
                            for i in g for j in h), len(g)*len(h))
    while len(members) > 1:
        _, a, b = min((distance(g,h), g,h) for g,h in combinations(members, 2))
        members.remove(a)
        members.remove(b)
        key = tuple(sorted(a+b))
        trees[key] = (trees[a],trees[b])
        members.append(key)
        members.sort()
    return trees[members[0]]


def unique_gapless(left, right, gap):
    # Each diagonal with intersecting ancestral state sets earns one. DP stores
    # best penalized score and number of attaining paths in each last-step state.
    n,m = len(left),len(right)
    table = [[{} for _ in range(m+1)] for _ in range(n+1)]
    table[0][0][0] = (Fraction(0), 1)
    for i in range(n+1):
        for j in range(m+1):
            steps = []
            if i and j:
                steps.append((i-1,j-1,0,int(bool(left[i-1] & right[j-1]))))
            if i:
                steps.append((i-1,j,1,0))
            if j:
                steps.append((i,j-1,2,0))
            for k,l,state,match in steps:
                alternatives = [(s+match-(gap if state and state != p else 0), count)
                                for p,(s,count) in table[k][l].items()]
                if alternatives:
                    best = max(x for x,_ in alternatives)
                    table[i][j][state] = best,sum(c for x,c in alternatives if x == best)
    best = max(x for x,_ in table[n][m].values())
    count = sum(c for x,c in table[n][m].values() if x == best)
    return best == sum(bool(a&b) for a,b in zip(left,right)) and count == 1


def check_progressive(rows, tree, gap):
    if isinstance(tree,int):
        return [set(a) for a in rows[tree]]
    a,b = (check_progressive(rows,v,gap) for v in tree)
    assert unique_gapless(a,b,gap)
    return [(x&y) or (x|y) for x,y in zip(a,b)]


def grouped(m,t=1):
    # Four leaves per group. Every other group is zero on the private characters.
    data = [[] for _ in range(4*m)]
    # 2K exceeds every within-group distance.
    marker = 3*t+3
    for g in range(m):
        for i,row in enumerate(data):
            in_group = i//4 == g
            row.extend([int(in_group)]*marker)
            row.extend([int(in_group and i%4 in (0,1))]*t)
            for target in (1,3):
                row.extend([int(in_group and i%4 == target)]*(t+1))
    return data


def join_groups(trees):
    result = trees[0]
    for tree in trees[1:]:
        result=(result,tree)
    return result


def main():
    patterns = [v for v in product(range(4),repeat=4)
                if all(c <= 1+max((-1,*v[:i])) for i,c in enumerate(v))]
    assert len(patterns)==15
    cases = 0
    for length in range(1,5):
        for columns in combinations_with_replacement(patterns,length):
            rows = list(zip(*columns))
            w = [1]*length
            costs, nearest = quartet_summary(rows)
            assert all_costs(rows,w)==costs
            d=[min(sum(a!=b for a,b in zip(rows[i],rows[j])) for i,j in pairs) for pairs in SPLITS]
            assert nearest==d
            for h,n in enumerate(nearest):
                if n==min(nearest):
                    assert 3*costs[h] <= 4*min(costs)
                    _,new=quartet_summary(rows,list(weighting(rows,h)))
                    assert new[h]==min(new)
            cases+=1
    rng=Random(11)
    for _ in range(600):
        cols=rng.choices(patterns,k=12)
        rows=list(zip(*cols)); w=[Fraction(rng.randrange(8),3) for _ in cols]
        costs,nearest=quartet_summary(rows,w)
        assert costs==all_costs(rows,w)
        assert all(3*costs[h]<=4*min(costs) for h in range(3) if nearest[h]==min(nearest))
    small=["AAA","ACC","CAA","CGG"]
    assert quartet_summary(small)==([5,6,6],[2,1,3])
    for rows in [small, ["CAAAA","CCCAA","AAAAA","AAACC"]]:
        for gap in [Fraction(1,100),1,5]:
            data=guard(rows)
            sets=[[{s} for s in word] for word in data]
            for a,b in combinations(sets,2):
                assert unique_gapless(a,b,gap)
            guide=merge_tree(data,[1]*len(data[0]))
            check_progressive(data,guide,gap)
            weighted=[Fraction(len(set(col)),fitch(col,guide)+1) for col in zip(*data)]
            assert fitch(tuple(range(4)),guide)==3
            assert merge_tree(data,weighted)==guide
    for m in range(1,5):
        rows=grouped(m)
        g=merge_tree(rows,[1]*len(rows[0]))
        gscore=sum(fitch(col,g) for col in zip(*rows))
        weights=[Fraction(len(set(col)),fitch(col,g)+1) for col in zip(*rows)]
        assert merge_tree(rows,weights)==g
        beats=0
        for shapes in product(range(3),repeat=m):
            trees=[]
            for j,h in enumerate(shapes):
                trees.append(tuple(tuple(4*j+i for i in pair) for pair in SPLITS[h]))
            score=sum(fitch(col,join_groups(trees)) for col in zip(*rows))
            beats+=score<gscore
        assert beats==3**m-2**m
    print(f"{cases} unordered quartet pattern multisets, 600 rational-weight profiles, "
          "two guarded examples at three gap prices, and 1–4 groups checked.")


if __name__ == "__main__":
    main()
